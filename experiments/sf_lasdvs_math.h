/*
 * sf_lasdvs_math.h
 * Exact 256-point negacyclic NTT over R_q = Z_q[X]/(X^256 + 1) (q = 8380417),
 * FIPS-202 SHA3-256 / SHAKE256, and F_q modular Gaussian elimination.
 */
#ifndef SF_LASDVS_MATH_H
#define SF_LASDVS_MATH_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <stdlib.h>
#include <math.h>

#define SD_N         256
#define SD_Q         8380417
#define SD_ZETA      1753       /* Primitive 512-th root of unity mod 8380417: 1753^256 = -1 mod q */
#define SD_LK        28         /* LaSDVS l + k = 5 + 23 = 28 */
#define SD_D         64         /* LaSDVS signer scalar bound d */
#define SD_SIGMA     8          /* LaSDVS discrete Gaussian width parameter */
#define SD_KAPPA     39         /* Sparse ternary challenge weight: 2^39 * C(256,39) > 2^180 */

#define SF_K_ROWS    4          /* Module-SIS rows (1024 Z_q equations: 245.0 Core-SVP bits) */
#define SF_L_COLS    9          /* Module-SIS / MLWE columns (5 secret + 4 error = 2304 coords: 165.3+ Core-SVP bits) */
#define SF_KEM_DIM   5          /* Rank-5 FO-MLWE KEM dimension (1280 secrets: 165.3 Core-SVP bits) */
#define SF_ETA       2          /* Short secret/error bound in [-2, 2] */
#define SF_MASK_B    131072     /* 2^17 */
#define SF_RESP_B    (SF_MASK_B - SF_ETA * SD_KAPPA) /* 130994 (2*130994+1 = 261989 < 2^18) */

typedef struct {
    int32_t c[SD_N];
} sd_poly_t;

/* -------------------- FIPS-202 Keccak-f[1600] -------------------- */
static const uint64_t SD_KECCAK_RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL,
    0x8000000080008000ULL, 0x000000000000808bULL, 0x0000000080000001ULL,
    0x8000000080008081ULL, 0x8000000000008009ULL, 0x000000000000008aULL,
    0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL,
    0x8000000000008003ULL, 0x8000000000008002ULL, 0x8000000000000080ULL,
    0x000000000000800aULL, 0x800000008000000aULL, 0x8000000080008081ULL,
    0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};

static const int SD_KECCAK_ROTC[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
};

static const int SD_KECCAK_PILN[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
};

static inline uint64_t sd_rotl64(uint64_t x, int s) {
    return (x << s) | (x >> (64 - s));
}

static void sd_keccak_f1600(uint64_t st[25]) {
    for (int r = 0; r < 24; ++r) {
        uint64_t bc[5], t;
        for (int i = 0; i < 5; ++i)
            bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
        for (int i = 0; i < 5; ++i) {
            t = bc[(i + 4) % 5] ^ sd_rotl64(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) st[j + i] ^= t;
        }
        t = st[1];
        for (int i = 0; i < 24; ++i) {
            int j = SD_KECCAK_PILN[i];
            bc[0] = st[j];
            st[j] = sd_rotl64(t, SD_KECCAK_ROTC[i]);
            t = bc[0];
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; ++i) bc[i] = st[j + i];
            for (int i = 0; i < 5; ++i)
                st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
        }
        st[0] ^= SD_KECCAK_RC[r];
    }
}

typedef struct {
    uint64_t st[25];
    uint8_t  buf[136];
    size_t   pos;
    int      finalized;
} sd_shake256_t;

static inline void sd_shake256_init(sd_shake256_t *ctx) {
    memset(ctx, 0, sizeof(*ctx));
}

static void sd_shake256_absorb(sd_shake256_t *ctx, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    while (len > 0) {
        size_t take = 136 - ctx->pos;
        if (take > len) take = len;
        memcpy(ctx->buf + ctx->pos, p, take);
        ctx->pos += take;
        p += take;
        len -= take;
        if (ctx->pos == 136) {
            for (int i = 0; i < 17; ++i) {
                uint64_t w = 0;
                for (int b = 0; b < 8; ++b) w |= ((uint64_t)ctx->buf[i * 8 + b]) << (8 * b);
                ctx->st[i] ^= w;
            }
            sd_keccak_f1600(ctx->st);
            ctx->pos = 0;
        }
    }
}

static void sd_shake256_squeeze(sd_shake256_t *ctx, void *out, size_t outlen) {
    uint8_t *p = (uint8_t *)out;
    if (!ctx->finalized) {
        memset(ctx->buf + ctx->pos, 0, 136 - ctx->pos);
        ctx->buf[ctx->pos] ^= 0x1F;
        ctx->buf[135] ^= 0x80;
        for (int i = 0; i < 17; ++i) {
            uint64_t w = 0;
            for (int b = 0; b < 8; ++b) w |= ((uint64_t)ctx->buf[i * 8 + b]) << (8 * b);
            ctx->st[i] ^= w;
        }
        sd_keccak_f1600(ctx->st);
        for (int i = 0; i < 17; ++i)
            for (int b = 0; b < 8; ++b)
                ctx->buf[i * 8 + b] = (uint8_t)(ctx->st[i] >> (8 * b));
        ctx->pos = 0;
        ctx->finalized = 1;
    }
    while (outlen > 0) {
        if (ctx->pos == 136) {
            sd_keccak_f1600(ctx->st);
            for (int i = 0; i < 17; ++i)
                for (int b = 0; b < 8; ++b)
                    ctx->buf[i * 8 + b] = (uint8_t)(ctx->st[i] >> (8 * b));
            ctx->pos = 0;
        }
        size_t take = 136 - ctx->pos;
        if (take > outlen) take = outlen;
        memcpy(p, ctx->buf + ctx->pos, take);
        ctx->pos += take;
        p += take;
        outlen -= take;
    }
}

static inline uint32_t sd_xof_u32(sd_shake256_t *ctx) {
    uint8_t b[4];
    sd_shake256_squeeze(ctx, b, 4);
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}

/* -------------------- Modular Arithmetic mod q = 8380417 -------------------- */
static inline int32_t sd_norm(int64_t x) {
    int64_t r = x % SD_Q;
    if (r < 0) r += SD_Q;
    return (int32_t)r;
}

static inline int32_t sd_center(int32_t x) {
    int32_t r = sd_norm(x);
    if (r > (SD_Q - 1) / 2) r -= SD_Q;
    return r;
}

static inline int32_t sd_add(int32_t a, int32_t b) {
    int32_t s = a + b;
    if (s >= SD_Q) s -= SD_Q;
    if (s < 0) s += SD_Q;
    return s;
}

static inline int32_t sd_sub(int32_t a, int32_t b) {
    int32_t d = a - b;
    if (d < 0) d += SD_Q;
    if (d >= SD_Q) d -= SD_Q;
    return d;
}

static inline int32_t sd_mul(int32_t a, int32_t b) {
    return sd_norm((int64_t)a * (int64_t)b);
}

static int32_t sd_pow(int32_t base, int32_t exp) {
    int32_t res = 1, cur = sd_norm(base);
    while (exp > 0) {
        if (exp & 1) res = sd_mul(res, cur);
        cur = sd_mul(cur, cur);
        exp >>= 1;
    }
    return res;
}

static inline int32_t sd_inv(int32_t a) {
    int32_t u = sd_norm(a);
    if (u == 0) return -1;
    return sd_pow(u, SD_Q - 2);
}

/* -------------------- 256-Point Negacyclic NTT -------------------- */
static int32_t SD_NTT_ZETAS[SD_N];
static int32_t SD_N_INV_MOD_Q;

static uint32_t sd_bitrev8(uint32_t x) {
    uint32_t r = 0;
    for (int i = 0; i < 8; ++i) {
        r = (r << 1) | (x & 1u);
        x >>= 1;
    }
    return r;
}

static int sd_ntt_init(void) {
    if (sd_pow(SD_ZETA, SD_N) != SD_Q - 1) return -1;
    for (uint32_t i = 0; i < SD_N; ++i)
        SD_NTT_ZETAS[i] = sd_pow(SD_ZETA, (int32_t)sd_bitrev8(i));
    SD_N_INV_MOD_Q = sd_inv(SD_N);
    return 0;
}

static void sd_poly_ntt(sd_poly_t *p) {
    int k = 0;
    for (int len = SD_N >> 1; len >= 1; len >>= 1) {
        for (int start = 0; start < SD_N; start += (len << 1)) {
            int32_t zeta = SD_NTT_ZETAS[++k];
            for (int j = start; j < start + len; ++j) {
                int32_t t = sd_mul(zeta, p->c[j + len]);
                p->c[j + len] = sd_sub(p->c[j], t);
                p->c[j] = sd_add(p->c[j], t);
            }
        }
    }
}

static void sd_poly_invntt(sd_poly_t *p) {
    int k = SD_N;
    for (int len = 1; len < SD_N; len <<= 1) {
        for (int start = 0; start < SD_N; start += (len << 1)) {
            int32_t zeta = sd_sub(0, SD_NTT_ZETAS[--k]);
            for (int j = start; j < start + len; ++j) {
                int32_t t = p->c[j];
                p->c[j] = sd_add(t, p->c[j + len]);
                p->c[j + len] = sd_mul(zeta, sd_sub(t, p->c[j + len]));
            }
        }
    }
    for (int i = 0; i < SD_N; ++i) p->c[i] = sd_mul(p->c[i], SD_N_INV_MOD_Q);
}

static void sd_poly_mul(sd_poly_t *out, const sd_poly_t *a, const sd_poly_t *b) {
    sd_poly_t ta = *a, tb = *b;
    sd_poly_ntt(&ta);
    sd_poly_ntt(&tb);
    for (int i = 0; i < SD_N; ++i) out->c[i] = sd_mul(ta.c[i], tb.c[i]);
    sd_poly_invntt(out);
}

static inline void sd_poly_add(sd_poly_t *out, const sd_poly_t *a, const sd_poly_t *b) {
    for (int i = 0; i < SD_N; ++i) out->c[i] = sd_add(a->c[i], b->c[i]);
}

static inline void sd_poly_sub(sd_poly_t *out, const sd_poly_t *a, const sd_poly_t *b) {
    for (int i = 0; i < SD_N; ++i) out->c[i] = sd_sub(a->c[i], b->c[i]);
}

static inline int32_t sd_poly_inf_norm(const sd_poly_t *a) {
    int32_t m = 0;
    for (int i = 0; i < SD_N; ++i) {
        int32_t v = sd_center(a->c[i]);
        if (v < 0) v = -v;
        if (v > m) m = v;
    }
    return m;
}

static inline double sd_poly_vec_l2(const sd_poly_t *v, int len) {
    double s = 0.0;
    for (int j = 0; j < len; ++j)
        for (int i = 0; i < SD_N; ++i) {
            double c = (double)sd_center(v[j].c[i]);
            s += c * c;
        }
    return sqrt(s);
}

static void sd_sample_uniform(sd_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, uint32_t idx) {
    sd_shake256_t ctx;
    sd_shake256_init(&ctx);
    sd_shake256_absorb(&ctx, dom, strlen(dom));
    sd_shake256_absorb(&ctx, seed, slen);
    sd_shake256_absorb(&ctx, &idx, sizeof(idx));
    uint32_t lim = UINT32_MAX - (UINT32_MAX % (uint32_t)SD_Q);
    for (int i = 0; i < SD_N; ++i) {
        uint32_t v;
        do { v = sd_xof_u32(&ctx); } while (v >= lim);
        out->c[i] = (int32_t)(v % (uint32_t)SD_Q);
    }
}

static void sd_sample_bounded(sd_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, uint32_t idx, int32_t bound) {
    sd_shake256_t ctx;
    sd_shake256_init(&ctx);
    sd_shake256_absorb(&ctx, dom, strlen(dom));
    sd_shake256_absorb(&ctx, seed, slen);
    sd_shake256_absorb(&ctx, &idx, sizeof(idx));
    uint32_t range = (uint32_t)(2 * bound + 1);
    uint32_t lim = UINT32_MAX - (UINT32_MAX % range);
    for (int i = 0; i < SD_N; ++i) {
        uint32_t v;
        do { v = sd_xof_u32(&ctx); } while (v >= lim);
        out->c[i] = sd_norm((int32_t)(v % range) - bound);
    }
}

/* Centered binomial discrete-Gaussian-like sampler with std ~ sigma = 8 (sum of 128 coin diffs => var = 64, std = 8.0) */
static void sd_sample_cbd_sigma8(sd_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, uint32_t idx) {
    sd_shake256_t ctx;
    sd_shake256_init(&ctx);
    sd_shake256_absorb(&ctx, dom, strlen(dom));
    sd_shake256_absorb(&ctx, seed, slen);
    sd_shake256_absorb(&ctx, &idx, sizeof(idx));
    for (int i = 0; i < SD_N; ++i) {
        uint64_t a0 = (uint64_t)sd_xof_u32(&ctx) | ((uint64_t)sd_xof_u32(&ctx) << 32);
        uint64_t a1 = (uint64_t)sd_xof_u32(&ctx) | ((uint64_t)sd_xof_u32(&ctx) << 32);
        uint64_t b0 = (uint64_t)sd_xof_u32(&ctx) | ((uint64_t)sd_xof_u32(&ctx) << 32);
        uint64_t b1 = (uint64_t)sd_xof_u32(&ctx) | ((uint64_t)sd_xof_u32(&ctx) << 32);
        int pop_a = 0, pop_b = 0;
        for (int k = 0; k < 64; ++k) {
            pop_a += (int)((a0 >> k) & 1ULL) + (int)((a1 >> k) & 1ULL);
            pop_b += (int)((b0 >> k) & 1ULL) + (int)((b1 >> k) & 1ULL);
        }
        out->c[i] = sd_norm(pop_a - pop_b);
    }
}

static void sd_sample_sparse_challenge(sd_poly_t *out, const char *dom, const uint8_t *seed, size_t slen, int weight) {
    sd_shake256_t ctx;
    sd_shake256_init(&ctx);
    sd_shake256_absorb(&ctx, dom, strlen(dom));
    sd_shake256_absorb(&ctx, seed, slen);
    memset(out, 0, sizeof(*out));
    uint8_t used[SD_N] = {0};
    int cnt = 0;
    while (cnt < weight) {
        uint32_t w = sd_xof_u32(&ctx);
        uint32_t pos = w & (SD_N - 1);
        if (!used[pos]) {
            used[pos] = 1;
            out->c[pos] = ((w >> 8) & 1u) ? 1 : (SD_Q - 1);
            cnt++;
        }
    }
}

/* F_q Gaussian elimination on an n_dim x n_dim linear system */
static int sd_fq_solve_linear(int n_dim, const int32_t *mat_in, const int32_t *rhs_in, int32_t *sol_out) {
    int32_t *M = (int32_t *)malloc((size_t)n_dim * (size_t)(n_dim + 1) * sizeof(int32_t));
    if (!M) return -1;
    for (int r = 0; r < n_dim; ++r) {
        for (int c = 0; c < n_dim; ++c) M[r * (n_dim + 1) + c] = sd_norm(mat_in[r * n_dim + c]);
        M[r * (n_dim + 1) + n_dim] = sd_norm(rhs_in[r]);
    }
    for (int col = 0; col < n_dim; ++col) {
        int piv = -1;
        for (int r = col; r < n_dim; ++r)
            if (M[r * (n_dim + 1) + col] != 0) { piv = r; break; }
        if (piv < 0) { free(M); return -1; }
        if (piv != col) {
            for (int c = col; c <= n_dim; ++c) {
                int32_t tmp = M[col * (n_dim + 1) + c];
                M[col * (n_dim + 1) + c] = M[piv * (n_dim + 1) + c];
                M[piv * (n_dim + 1) + c] = tmp;
            }
        }
        int32_t pinv = sd_inv(M[col * (n_dim + 1) + col]);
        for (int c = col; c <= n_dim; ++c)
            M[col * (n_dim + 1) + c] = sd_mul(M[col * (n_dim + 1) + c], pinv);
        for (int r = 0; r < n_dim; ++r) {
            if (r == col) continue;
            int32_t f = M[r * (n_dim + 1) + col];
            if (f == 0) continue;
            for (int c = col; c <= n_dim; ++c)
                M[r * (n_dim + 1) + c] = sd_sub(M[r * (n_dim + 1) + c], sd_mul(f, M[col * (n_dim + 1) + c]));
        }
    }
    for (int r = 0; r < n_dim; ++r) sol_out[r] = M[r * (n_dim + 1) + n_dim];
    free(M);
    return 0;
}

#endif /* SF_LASDVS_MATH_H */
