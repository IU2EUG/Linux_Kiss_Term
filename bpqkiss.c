// bpq_kiss_terminal.c
// Terminale AX.25 "connesso" su KISS/TCP (es. UZ7HO Soundmodem) per BBS BPQ
// - Handshake SABM/UA (riconoscimento bit P/F)
// - I-frame con finestra (K) e ACK (RR/RNR/REJ) + ritrasmissioni (T1/N2)
// - Keepalive T3 (RR con Poll)
// - UI stile monitor (output sopra, input riga sotto)
//
// NOTE:
// * Implementazione LAPB semplificata, modulo-8 (SABM). Niente SABME/mod-128, FRMR o SREJ.
// * Nessun digipeater nel TX (accetta RX con path e lo ignora).
// * Payload I-frame limitato a 220 byte.
// * A fine riga aggiunge CR se manca (utile con molte BBS BPQ).
//
// Build:
//   gcc -O2 -Wall -Wextra -pthread -o bpq_kiss_terminal bpq_kiss_terminal.c -lncurses
// Esecuzione:
//   ./bpq_kiss_terminal <host> <porta> <src> <dst> [--tncport N] [--k 4] [--t1 7000] [--n2 10] [--t3 30000]

#define _GNU_SOURCE
#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <netdb.h>
#include <ncurses.h>
#include <pthread.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

// ====== KISS ======
#define FEND  0xC0
#define FESC  0xDB
#define TFEND 0xDC
#define TFESC 0xDD

#define KISS_DATA 0x00

// ====== AX.25 ======
#define AX25_CTRL_UI       0x03
#define AX25_PID_NO_L3     0xF0

// U-frames base (senza P/F)
#define AX25_U_SABM_P 0x2F
#define AX25_U_UA_F   0x63
#define AX25_U_DISC_P 0x43
#define AX25_U_DM_F   0x0F

// Helpers U-frame: maschera bit P/F (bit 4)
static inline bool is_SABM(uint8_t c){ return (c & 0xEF) == 0x2F; } // 0x2F/0x3F
static inline bool is_UA  (uint8_t c){ return (c & 0xEF) == 0x63; } // 0x63/0x73
static inline bool is_DISC(uint8_t c){ return (c & 0xEF) == 0x43; } // 0x43/0x53
static inline bool is_DM  (uint8_t c){ return (c & 0xEF) == 0x0F; } // 0x0F/0x1F

// S-frames type
#define S_TYPE_RR  0
#define S_TYPE_RNR 1
#define S_TYPE_REJ 2

static volatile sig_atomic_t g_running = 1;
static void handle_sigint(int s){ (void)s; g_running = 0; }

// ===== util tempo =====
static uint64_t now_ms(){
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec*1000ULL + (uint64_t)ts.tv_nsec/1000000ULL;
}
static void ts_hhmmss(char *buf, size_t n){
    time_t t=time(NULL);
    struct tm tmv;
    localtime_r(&t,&tmv);
    strftime(buf,n,"%H:%M:%S",&tmv);
}

// ===== TCP connect =====
static int tcp_connect(const char *host, const char *port){
    struct addrinfo hints, *res=NULL, *rp=NULL;
    memset(&hints, 0, sizeof(hints));
    hints.ai_family   = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;

    int err = getaddrinfo(host, port, &hints, &res);
    if(err){
        fprintf(stderr, "getaddrinfo: %s\n", gai_strerror(err));
        return -1;
    }
    int s = -1;
    for(rp=res; rp; rp=rp->ai_next){
        s = socket(rp->ai_family, rp->ai_socktype, rp->ai_protocol);
        if(s==-1) continue;
        if(connect(s, rp->ai_addr, rp->ai_addrlen)==0) break;
        close(s); s=-1;
    }
    freeaddrinfo(res);
    if(s==-1) perror("connect");
    return s;
}

// ===== AX.25 address encode/decode =====
static void parse_callsign(const char *in, char *base_out, int *ssid_out){
    char tmp[16]={0};
    size_t j=0;
    for(size_t i=0; in[i] && j<sizeof(tmp)-1; ++i){
        if(in[i]!=' ') tmp[j++]=(char)toupper((unsigned char)in[i]);
    }
    char *dash = strchr(tmp,'-');
    int ssid=0;
    if(dash){
        *dash='\0';
        ssid=atoi(dash+1);
    }
    if(ssid<0) ssid=0;
    if(ssid>15) ssid=15;
    strncpy(base_out,tmp,15);
    base_out[15]='\0';
    *ssid_out=ssid;
}

static void ax25_addr_encode(const char *cs, int ssid, uint8_t out[7], bool last){
    char pad[6]={' ',' ',' ',' ',' ',' '};
    size_t n=strlen(cs); if(n>6) n=6;
    memcpy(pad,cs,n);
    for(int i=0;i<6;++i) out[i] = ((uint8_t)pad[i])<<1;
    uint8_t ss = 0x60 | ((uint8_t)(ssid & 0x0F) << 1); // C-bit non gestito
    if(last) ss |= 0x01;
    out[6]=ss;
}

static void callsign_decode(const uint8_t *addr, char *out, size_t outsz){
    char call[7]={0};
    for(int i=0;i<6;++i) call[i]=(char)(addr[i]>>1);
    for(int i=5;i>=0;--i){
        if(call[i]==' ') call[i]=0;
        else break;
    }
    int ssid=(addr[6]>>1)&0x0F;
    if(ssid) snprintf(out,outsz,"%s-%d",call,ssid);
    else snprintf(out,outsz,"%s",call);
}

// Fine campo indirizzi -> offset CONTROL
static int ax25_find_ctrl_offset(const uint8_t *frm, size_t len){
    size_t off=0;
    while(off+7<=len){
        uint8_t e = frm[off+6] & 0x01;
        off += 7;
        if(e) break;
    }
    if(off>=len) return -1;
    return (int)off;
}

// ===== Build frames =====
static int build_u(const char *src, const char *dst, uint8_t ctrl, uint8_t *out, size_t outlen){
    if(outlen < 15) return -1;
    char s[16], d[16]; int ss=0, ds=0;
    parse_callsign(src,s,&ss);
    parse_callsign(dst,d,&ds);
    uint8_t *p=out, a[7];
    ax25_addr_encode(d,ds,a,false); memcpy(p,a,7); p+=7;
    ax25_addr_encode(s,ss,a,true);  memcpy(p,a,7); p+=7;
    *p++=ctrl;
    return (int)(p-out);
}

static int build_s(const char *src, const char *dst, int stype, uint8_t nr, int pf, uint8_t *out, size_t outlen){
    if(outlen < 15) return -1;
    char s[16], d[16]; int ss=0, ds=0;
    parse_callsign(src,s,&ss);
    parse_callsign(dst,d,&ds);
    uint8_t *p=out, a[7];
    ax25_addr_encode(d,ds,a,false); memcpy(p,a,7); p+=7;
    ax25_addr_encode(s,ss,a,true);  memcpy(p,a,7); p+=7;
    uint8_t ctrl = 0x01 | ((stype & 0x03) << 2) | ((pf?1:0) << 4) | ((nr & 0x07) << 5);
    *p++ = ctrl;
    return (int)(p-out);
}

static int build_i(const char *src, const char *dst, uint8_t ns, uint8_t nr, int pf,
                   const uint8_t *info, size_t ilen, uint8_t *out, size_t outlen){
    if(outlen < 16+ilen) return -1;
    char s[16], d[16]; int ss=0, ds=0;
    parse_callsign(src,s,&ss);
    parse_callsign(dst,d,&ds);
    uint8_t *p=out, a[7];
    ax25_addr_encode(d,ds,a,false); memcpy(p,a,7); p+=7;
    ax25_addr_encode(s,ss,a,true);  memcpy(p,a,7); p+=7;
    uint8_t ctrl = ((ns & 0x07) << 1) | ((pf?1:0) << 4) | ((nr & 0x07) << 5);
    *p++ = ctrl;
    *p++ = AX25_PID_NO_L3;
    memcpy(p, info, ilen); p += ilen;
    return (int)(p-out);
}

// ===== KISS =====
static size_t kiss_escape(const uint8_t *in, size_t inlen, uint8_t *out, size_t outlen){
    size_t o=0;
    for(size_t i=0;i<inlen;++i){
        if(o>=outlen) break;
        if(in[i]==FEND){
            if(o+2>outlen) break; out[o++]=FESC; out[o++]=TFEND;
        } else if(in[i]==FESC){
            if(o+2>outlen) break; out[o++]=FESC; out[o++]=TFESC;
        } else {
            out[o++]=in[i];
        }
    }
    return o;
}

static int kiss_send_frame(int sock, int tnc_port, const uint8_t *payload, size_t len){
    size_t max = 1 + 1 + len*2 + 1;
    uint8_t *buf = (uint8_t*)malloc(max);
    if(!buf) return -1;
    size_t o=0;
    buf[o++]=FEND;
    buf[o++]=(uint8_t)((tnc_port<<4) | KISS_DATA);
    o += kiss_escape(payload,len,buf+o,max-o);
    buf[o++]=FEND;
    ssize_t w=send(sock, buf, o, 0);
    free(buf);
    return (w==(ssize_t)o)?0:-1;
}

static size_t kiss_unescape(const uint8_t *in, size_t inlen, uint8_t *out, size_t outlen){
    size_t o=0;
    for(size_t i=0;i<inlen;++i){
        if(o>=outlen) break;
        if(in[i]==FESC && i+1<inlen){
            if(in[i+1]==TFEND) out[o++]=FEND;
            else if(in[i+1]==TFESC) out[o++]=FESC;
            i++;
        } else {
            out[o++]=in[i];
        }
    }
    return o;
}

// ===== Stato LAPB =====
typedef enum { ST_DISCONNECTED=0, ST_AWAIT_UA, ST_CONNECTED, ST_AWAIT_UA_DISC } lapb_state_t;

typedef struct {
    uint8_t  data[300];
    size_t   len;
    uint8_t  ns;         // numero di sequenza assegnato quando spedito
    bool     in_use;     // slot occupato
    bool     need_retx;  // deve essere ritrasmesso (mantieni ns)
} txslot_t;

#define MAX_TX_SLOTS 8
#define MAX_INFO 220

typedef struct {
    // rete
    int sock; int tnc_port;
    // identità
    char src[16]; char dst[16];
    // ncurses
    WINDOW *w_out, *w_in;
    // parametri LAPB
    int K;      // window size (<=7)
    int N2;     // max ritrasmissioni
    int T1_ms;  // timeout ritrasmissione
    int T3_ms;  // keepalive (RR poll)
    // variabili LAPB
    lapb_state_t st;
    uint8_t V_S, V_A, V_R; // send, acked, recv expected
    bool remote_busy;
    // timer
    uint64_t t1_start_ms; bool t1_running; int t1_retries;
    uint64_t t3_last_ms;
    // coda TX
    txslot_t slots[MAX_TX_SLOTS];
    // buffer KISS RX
    uint8_t frbuf[4096]; size_t flen; bool in_frame;
    // sync
    pthread_mutex_t m; pthread_cond_t cv;
} ctx_t;

static int mod8_inc(int v){ return (v+1) & 0x07; }
static int mod8_diff(int a, int b){ return (a - b) & 0x07; }

static const char* ctrl_u_name(uint8_t c){
    if (is_SABM(c)) return (c & 0x10) ? "SABM F" : "SABM";
    if (is_UA(c))   return (c & 0x10) ? "UA F"   : "UA";
    if (is_DISC(c)) return (c & 0x10) ? "DISC F" : "DISC";
    if (is_DM(c))   return (c & 0x10) ? "DM F"   : "DM";
    return "U";
}

// --- Output "pulito": niente newline forzati ---
static void wprint_sanitized(WINDOW *w, const uint8_t *buf, size_t len){
    int last = -1;
    for(size_t i=0;i<len;i++){
        unsigned char ch = buf[i];
        if(ch == '\r') ch = '\n';
        if(ch == '\n'){
            if(last=='\n') continue; // collassa CRLF o LF LF
            waddch(w, '\n');
            last='\n';
            continue;
        }
        if(ch == '\t'){
            waddch(w,' '); waddch(w,' '); waddch(w,' '); waddch(w,' ');
            last=' ';
            continue;
        }
        if(ch == 0) continue;            // ignora NUL
        if(!isprint(ch)) continue;       // scarta controlli vari
        waddch(w, ch);
        last = ch;
    }
    wrefresh(w);
}

static void ui_log(WINDOW *w, const char *fmt, ...){
    va_list ap; va_start(ap,fmt);
    vw_printw(w,fmt,ap);
    va_end(ap);
    wrefresh(w);
}
static void print_monitor_line(WINDOW *w, const char *src, const char *dst, const char *tag){
    char ts[16]; ts_hhmmss(ts,sizeof(ts));
    wprintw(w, "Fm %s To %s <%s> [%s]\n", src,dst,tag,ts);
    wrefresh(w);
}

// ========== invio primitive ==========
static void send_u_frame(ctx_t *c, uint8_t u){
    uint8_t ax[64]; int n=build_u(c->src,c->dst,u,ax,sizeof(ax));
    if(n>0) (void)kiss_send_frame(c->sock,c->tnc_port,ax,(size_t)n);
}
static void send_s_frame(ctx_t *c, int stype, uint8_t nr, int pf){
    uint8_t ax[64]; int n=build_s(c->src,c->dst,stype,nr,pf,ax,sizeof(ax));
    if(n>0) (void)kiss_send_frame(c->sock,c->tnc_port,ax,(size_t)n);
}
static void start_t1(ctx_t *c){ c->t1_start_ms=now_ms(); c->t1_running=true; }
static void stop_t1(ctx_t *c){ c->t1_running=false; c->t1_retries=0; }
static int outstanding(ctx_t *c){ return mod8_diff(c->V_S, c->V_A); }

// Invio ritrasmissioni in ordine di sequenza da V_A a V_S-1
static bool try_send_retx_in_order(ctx_t *c){
    bool sent=false;
    uint8_t cur = c->V_A;
    while(outstanding(c) < c->K && cur != c->V_S){
        // cerca slot con ns==cur e need_retx=true
        int idx=-1;
        for(int i=0;i<MAX_TX_SLOTS;i++){
            if(c->slots[i].in_use && c->slots[i].need_retx && c->slots[i].ns==cur){ idx=i; break; }
        }
        if(idx==-1) break; // niente da ritrasmettere nell'ordine atteso
        // ricostruisci I frame riusando ns=cur
        uint8_t ax[600]; uint8_t nr=c->V_R;
        int n=build_i(c->src,c->dst,cur,nr,0,c->slots[idx].data,c->slots[idx].len,ax,sizeof(ax));
        if(n<=0){ c->slots[idx].in_use=false; c->slots[idx].need_retx=false; cur = (uint8_t)mod8_inc(cur); continue; }
        if(kiss_send_frame(c->sock,c->tnc_port,ax,(size_t)n)==0){
            c->slots[idx].need_retx=false; // rimane in_use finché non arriva ack
            // V_S NON cambia durante le ritrasmissioni
            sent=true;
        }else{
            break;
        }
        cur = (uint8_t)mod8_inc(cur);
    }
    return sent;
}

static void try_send_window(ctx_t *c){
    if(c->st!=ST_CONNECTED || c->remote_busy) return;

    // 1) prima soddisfa le ritrasmissioni richieste (ordine da V_A -> V_S-1)
    if(try_send_retx_in_order(c)){
        // se abbiamo inviato ritrasmissioni e la finestra è ancora aperta,
        // potremo scendere a inviare nuovi frame
        ;
    }

    // 2) poi, se c'è ancora spazio di finestra, invia nuovi frame (ns = V_S)
    while(outstanding(c) < c->K){
        int idx=-1;
        for(int i=0;i<MAX_TX_SLOTS;i++){
            if(c->slots[i].in_use && c->slots[i].ns==0xFF && !c->slots[i].need_retx){ idx=i; break; }
        }
        if(idx==-1) break; // niente nuovi da inviare
        uint8_t ax[600]; uint8_t ns=c->V_S, nr=c->V_R;
        int n=build_i(c->src,c->dst,ns,nr,0,c->slots[idx].data,c->slots[idx].len,ax,sizeof(ax));
        if(n<=0){ c->slots[idx].in_use=false; continue; }
        if(kiss_send_frame(c->sock,c->tnc_port,ax,(size_t)n)==0){
            c->slots[idx].ns=ns;
            c->V_S = (uint8_t)mod8_inc(c->V_S);
            if(!c->t1_running) start_t1(c);
        } else {
            break;
        }
    }
}

static void enqueue_line(ctx_t *c, const uint8_t *data, size_t len){
    size_t off=0;
    while(off<len){
        size_t chunk = len-off; if(chunk>MAX_INFO) chunk=MAX_INFO;
        int freeidx=-1;
        for(int i=0;i<MAX_TX_SLOTS;i++){
            if(!c->slots[i].in_use){ freeidx=i; break; }
        }
        if(freeidx==-1){
            try_send_window(c);
            for(int i=0;i<MAX_TX_SLOTS;i++){
                if(!c->slots[i].in_use){ freeidx=i; break; }
            }
            if(freeidx==-1) return; // coda piena, scarta chunk
        }
        c->slots[freeidx].len=chunk;
        memcpy(c->slots[freeidx].data, data+off, chunk);
        c->slots[freeidx].in_use=true;
        c->slots[freeidx].ns=0xFF;          // non ancora spedito
        c->slots[freeidx].need_retx=false;  // non in ritx
        off+=chunk;
    }
    try_send_window(c);
}

static void ack_upto(ctx_t *c, uint8_t nr){
    while(c->V_A != nr){
        for(int i=0;i<MAX_TX_SLOTS;i++){
            if(c->slots[i].in_use && c->slots[i].ns==c->V_A){
                c->slots[i].in_use=false; c->slots[i].need_retx=false;
                break;
            }
        }
        c->V_A = (uint8_t)mod8_inc(c->V_A);
    }
    if(outstanding(c)==0) stop_t1(c);
}

static void mark_retransmit_from(ctx_t *c, uint8_t nr){
    // marca da nr fino a V_S-1
    uint8_t s = nr;
    while(s != c->V_S){
        for(int i=0;i<MAX_TX_SLOTS;i++){
            if(c->slots[i].in_use && c->slots[i].ns==s){
                c->slots[i].need_retx=true;
                break;
            }
        }
        s = (uint8_t)mod8_inc(s);
    }
    // Non tocchiamo V_S: i numeri restano quelli originali
}

// ========== RX processing ==========
static void handle_frame(ctx_t *c, const uint8_t *ax, size_t alen){
    // minimo DST+SRC + CTRL (U/S: 14+1)
    if(alen < 15) return;
    int ctrl_off = ax25_find_ctrl_offset(ax, alen);
    if(ctrl_off < 0 || (size_t)ctrl_off >= alen) return;

    char dst[16], src[16];
    callsign_decode(ax+0, dst, sizeof(dst));
    callsign_decode(ax+7, src, sizeof(src));
    uint8_t ctrl = ax[ctrl_off];

    // Direzioni interessanti per la nostra sessione
    bool dir_remote_to_us = (strcmp(dst, c->src)==0 && strcmp(src, c->dst)==0);
    bool dir_us_to_remote = (strcmp(dst, c->dst)==0 && strcmp(src, c->src)==0);
    bool is_ours_pair     = (dir_remote_to_us || dir_us_to_remote);

    // --- Filtra tutto ciò che non appartiene alla nostra coppia di nominativi ---
    if(!is_ours_pair) return;

    // UI (mostro solo se dal peer a noi)
    if(ctrl == AX25_CTRL_UI){
        if(!dir_remote_to_us) return;
        size_t pid_off = (size_t)ctrl_off+1;
        uint8_t pid = (pid_off<alen)?ax[pid_off]:0x00;
        const uint8_t *info=NULL; size_t ilen=0;
        if(pid_off < alen){
            if(pid == AX25_PID_NO_L3){ info = ax + pid_off + 1; ilen = alen - (pid_off + 1); }
            else { info = ax + pid_off; ilen = alen - pid_off; }
        }
        char ts[16]; ts_hhmmss(ts,sizeof(ts));
        wprintw(c->w_out,"Fm %s To %s <UI> [%s]\n", src,dst,ts);
        if(ilen) wprint_sanitized(c->w_out, info, ilen);
        return;
    }

    // U-frames (SABM/UA/DM/DISC) — cambio stato SOLO se dal peer a noi
    if(is_UA(ctrl) && dir_remote_to_us){
        print_monitor_line(c->w_out, src,dst, ctrl_u_name(ctrl));
        if(c->st==ST_AWAIT_UA){
            c->st=ST_CONNECTED; stop_t1(c);
            c->V_A=c->V_S=c->V_R=0; c->remote_busy=false;
            c->t3_last_ms=now_ms();
            ui_log(c->w_out, "Collegato. Puoi scrivere comandi per la BBS.\n");
        } else if(c->st==ST_AWAIT_UA_DISC){
            c->st=ST_DISCONNECTED; stop_t1(c);
        }
        return;
    }
    if(is_DM(ctrl) && dir_remote_to_us){
        print_monitor_line(c->w_out, src,dst, ctrl_u_name(ctrl));
        c->st=ST_DISCONNECTED; stop_t1(c); return;
    }
    if(is_DISC(ctrl) && dir_remote_to_us){
        print_monitor_line(c->w_out, src,dst, ctrl_u_name(ctrl));
        send_u_frame(c, (uint8_t)(AX25_U_UA_F | (ctrl & 0x10))); // UA rispondi a DISC
        c->st=ST_DISCONNECTED; stop_t1(c); return;
    }
    if(is_SABM(ctrl) && dir_remote_to_us){
        print_monitor_line(c->w_out, src,dst, ctrl_u_name(ctrl));
        c->st=ST_CONNECTED; c->V_A=c->V_S=c->V_R=0; c->remote_busy=false;
        send_u_frame(c, (uint8_t)(AX25_U_UA_F | (ctrl & 0x10))); // accetta con UA
        return;
    }

    // I e S frame: gestisco SOLO se dal peer a noi
    if(!dir_remote_to_us) return;

    // I-frame
    if( (ctrl & 0x01) == 0 ){
        uint8_t ns = (uint8_t)((ctrl >> 1) & 0x07);
        uint8_t nr = (uint8_t)((ctrl >> 5) & 0x07);
        int pf = (ctrl>>4)&1;

        // Ack dei nostri TX (piggyback del peer)
        pthread_mutex_lock(&c->m); ack_upto(c, nr); pthread_mutex_unlock(&c->m);

        if(ns == c->V_R){
            size_t pid_off = (size_t)ctrl_off+1;
            uint8_t pid = (pid_off<alen)?ax[pid_off]:0x00;
            const uint8_t *info=NULL; size_t ilen=0;
            if(pid==AX25_PID_NO_L3){
                info = ax + pid_off + 1;
                ilen = (alen > pid_off+1) ? (alen - (pid_off+1)) : 0;
            } else {
                info = ax + pid_off;
                ilen = (alen > pid_off) ? (alen - pid_off) : 0;
            }
            if(ilen) wprint_sanitized(c->w_out, info, ilen);

            // Avanzamento del next expected
            c->V_R = (uint8_t)mod8_inc(c->V_R);

            // ACK: RR immediato per sbloccare il peer
            send_s_frame(c, c->remote_busy?S_TYPE_RNR:S_TYPE_RR, c->V_R, 0);
            if(pf){ send_s_frame(c, c->remote_busy?S_TYPE_RNR:S_TYPE_RR, c->V_R, 1); }

            c->t3_last_ms=now_ms();
        } else {
            // fuori sequenza -> REJ dal nostro V_R
            send_s_frame(c, S_TYPE_REJ, c->V_R, 0);
        }
        return;
    }

    // S-frame
    if( (ctrl & 0x03) == 0x01 ){
        uint8_t stype = (uint8_t)((ctrl >> 2) & 0x03);
        uint8_t nr = (uint8_t)((ctrl >> 5) & 0x07);
        int pf = (ctrl>>4)&1;

        // Ack dei nostri TX (piggyback nel S)
        pthread_mutex_lock(&c->m); ack_upto(c, nr); pthread_mutex_unlock(&c->m);

        if(stype==S_TYPE_RR){
            c->remote_busy=false;
            if(pf){ send_s_frame(c, S_TYPE_RR, c->V_R, 1); }
            try_send_window(c);
        } else if(stype==S_TYPE_RNR){
            c->remote_busy=true;
            if(pf){ send_s_frame(c, S_TYPE_RNR, c->V_R, 1); }
        } else if(stype==S_TYPE_REJ){
            // marca per ritrasmissione da nr a V_S-1, poi prova a spedire
            mark_retransmit_from(c, nr);
            if(pf){ send_s_frame(c, c->remote_busy?S_TYPE_RNR:S_TYPE_RR, c->V_R, 1); } // rispondi al Poll
            try_send_window(c);
        }
        c->t3_last_ms=now_ms();
        (void)pf;
        return;
    }
}

// ========== RX thread ===========
static void *rx_thread(void *arg){
    ctx_t *c=(ctx_t*)arg; uint8_t inb[4096];
    while(g_running){
        ssize_t r=recv(c->sock,inb,sizeof(inb),0);
        if(r==0){ g_running=0; break; }
        if(r<0){ if(errno==EINTR) continue; g_running=0; break; }
        for(ssize_t i=0;i<r;i++){
            uint8_t b=inb[i];
            if(b==FEND){
                if(c->in_frame && c->flen>=1){
                    uint8_t cmd=c->frbuf[0];
                    if( (cmd & 0x0F) == KISS_DATA ){
                        uint8_t pay[4096];
                        size_t plen = kiss_unescape(c->frbuf+1, c->flen-1, pay, sizeof(pay));
                        if(plen>0) handle_frame(c, pay, plen);
                    }
                }
                c->in_frame=true; c->flen=0;
            } else {
                if(c->in_frame && c->flen < sizeof(c->frbuf)) c->frbuf[c->flen++]=b;
            }
        }
    }
    return NULL;
}

// ========== Timer thread (T1/T3) ===========
static void *timer_thread(void *arg){
    ctx_t *c=(ctx_t*)arg;
    while(g_running){
        usleep(100000); // 100 ms tick
        uint64_t now=now_ms();
        if(c->st==ST_AWAIT_UA){
            if(c->t1_running && now - c->t1_start_ms >= (uint64_t)c->T1_ms){
                c->t1_start_ms=now; c->t1_retries++;
                if(c->t1_retries > c->N2){
                    ui_log(c->w_out, "Connessione fallita (N2).\n");
                    c->st=ST_DISCONNECTED; stop_t1(c);
                } else {
                    ui_log(c->w_out, ">> Ritrasmetto SABM (tentativo %d)\n", c->t1_retries+1);
                    send_u_frame(c, (uint8_t)(AX25_U_SABM_P | 0x10));
                }
            }
        } else if(c->st==ST_CONNECTED){
            if(c->t1_running && now - c->t1_start_ms >= (uint64_t)c->T1_ms){
                c->t1_start_ms=now; c->t1_retries++;
                if(c->t1_retries > c->N2){
                    ui_log(c->w_out, "Timeout T1 (N2 superato). Disconnessione.\n");
                    send_u_frame(c, (uint8_t)(AX25_U_DISC_P | 0x10));
                    c->st=ST_AWAIT_UA_DISC;
                } else {
                    ui_log(c->w_out, ">> T1 scaduto, ritrasmetto da V(A)\n");
                    mark_retransmit_from(c, c->V_A);
                    try_send_window(c);
                }
            }
            if(now - c->t3_last_ms >= (uint64_t)c->T3_ms){
                c->t3_last_ms=now;
                send_s_frame(c, c->remote_busy?S_TYPE_RNR:S_TYPE_RR, c->V_R, 1);
            }
        } else if(c->st==ST_AWAIT_UA_DISC){
            if(c->t1_running && now - c->t1_start_ms >= (uint64_t)c->T1_ms){
                c->t1_start_ms=now; c->t1_retries++;
                if(c->t1_retries > c->N2){
                    ui_log(c->w_out, "Chiusura forzata.\n");
                    c->st=ST_DISCONNECTED; stop_t1(c);
                } else {
                    send_u_frame(c, (uint8_t)(AX25_U_DISC_P | 0x10));
                }
            }
        }
    }
    return NULL;
}

// ===== UI layout =====
static void draw_layout(WINDOW **wo, WINDOW **wi){
    int rows,cols; getmaxyx(stdscr,rows,cols);
    int in_h=3, out_h=rows-in_h;
    *wo=newwin(out_h,cols,0,0);
    *wi=newwin(in_h,cols,out_h,0);
    scrollok(*wo,TRUE);
    box(*wi,0,0);
    mvwprintw(*wi,1,1,"> ");
    wrefresh(*wo); wrefresh(*wi);
}

int main(int argc, char **argv){
    if(argc < 5){
        fprintf(stderr,"Uso: %s <host> <porta> <src_callsign> <dst_callsign> [--tncport N] [--k 4] [--t1 7000] [--n2 10] [--t3 30000]\n", argv[0]);
        return 1;
    }
    const char *host=argv[1], *port=argv[2], *src=argv[3], *dst=argv[4];
    int tnc_port=0, K=4, T1=7000, N2=10, T3=30000;
    for(int i=5;i<argc;i++){
        if(strcmp(argv[i],"--tncport")==0 && i+1<argc){ tnc_port=atoi(argv[++i]); }
        else if(strcmp(argv[i],"--k")==0 && i+1<argc){ K=atoi(argv[++i]); if(K<1) K=1; if(K>7) K=7; }
        else if(strcmp(argv[i],"--t1")==0 && i+1<argc){ T1=atoi(argv[++i]); }
        else if(strcmp(argv[i],"--n2")==0 && i+1<argc){ N2=atoi(argv[++i]); }
        else if(strcmp(argv[i],"--t3")==0 && i+1<argc){ T3=atoi(argv[++i]); }
    }

    int sock=tcp_connect(host,port); if(sock<0) return 2;

    // ncurses
    initscr(); cbreak(); noecho(); keypad(stdscr,TRUE);
    WINDOW *w_out=NULL,*w_in=NULL; draw_layout(&w_out,&w_in);

    // stato
    ctx_t c;
    memset(&c, 0, sizeof(c));
    c.sock=sock; c.tnc_port=tnc_port; c.w_out=w_out; c.w_in=w_in;
    strncpy(c.src,src,sizeof(c.src)-1); c.src[sizeof(c.src)-1]='\0';
    strncpy(c.dst,dst,sizeof(c.dst)-1); c.dst[sizeof(c.dst)-1]='\0';
    c.K=K; c.N2=N2; c.T1_ms=T1; c.T3_ms=T3; c.st=ST_AWAIT_UA;
    c.V_A=c.V_S=c.V_R=0; c.t1_retries=0; c.remote_busy=false;
    pthread_mutex_init(&c.m,NULL); pthread_cond_init(&c.cv,NULL);
    for(int i=0;i<MAX_TX_SLOTS;i++){ c.slots[i].in_use=false; c.slots[i].ns=0xFF; c.slots[i].need_retx=false; }

    // segnali
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler=handle_sigint;
    sigaction(SIGINT,&sa,NULL); sigaction(SIGTERM,&sa,NULL);

    // thread
    pthread_t th_rx, th_tm; pthread_create(&th_rx,NULL,rx_thread,&c); pthread_create(&th_tm,NULL,timer_thread,&c);

    // banner
    ui_log(w_out, "Connesso a %s:%s | KISS tnc-port=%d | Src=%s -> Dst=%s | K=%d T1=%dms N2=%d T3=%dms\n",
           host,port,tnc_port,src,dst,K,T1,N2,T3);

    // handshake
    ui_log(w_out, ">> SABM...\n");
    send_u_frame(&c, (uint8_t)(AX25_U_SABM_P | 0x10)); // P=1
    c.t1_retries=0; c.t1_start_ms=now_ms(); c.t1_running=true;

    // input loop
    char line[1024]; size_t llen=0; line[0]='\0';
    box(w_in,0,0); mvwprintw(w_in,1,1,"> "); wrefresh(w_in);
    while(g_running){
        int ch = wgetch(w_in); if(ch==ERR) continue;
        if(ch=='\n' || ch=='\r'){
            if(llen>0){
                size_t send_len=llen; uint8_t buf[2048];
                memcpy(buf,line,send_len);
                if(buf[send_len-1] != '\r' && buf[send_len-1] != '\n') buf[send_len++]='\r';
                enqueue_line(&c, buf, send_len);
            }
            llen=0; line[0]='\0';
            werase(w_in); box(w_in,0,0); mvwprintw(w_in,1,1,"> "); wrefresh(w_in);
        } else if(ch==24 /*Ctrl-X*/){
            g_running=0; break;
        } else if(ch==KEY_BACKSPACE || ch==127 || ch==8){
            if(llen>0){
                llen--; line[llen]='\0';
                werase(w_in); box(w_in,0,0); mvwprintw(w_in,1,1,"> %s",line); wrefresh(w_in);
            }
        } else if(isprint(ch)){
            if(llen+1<sizeof(line)){
                line[llen++]=(char)ch; line[llen]='\0';
                werase(w_in); box(w_in,0,0); mvwprintw(w_in,1,1,"> %s",line); wrefresh(w_in);
            }
        }
    }

    // chiusura
    if(c.st==ST_CONNECTED){
        ui_log(w_out, ">> DISC...\n");
        send_u_frame(&c, (uint8_t)(AX25_U_DISC_P | 0x10));
    }
    g_running=0;
    pthread_cancel(th_rx); pthread_cancel(th_tm);
    pthread_join(th_rx,NULL); pthread_join(th_tm,NULL);
    endwin(); close(sock);
    return 0;
}

