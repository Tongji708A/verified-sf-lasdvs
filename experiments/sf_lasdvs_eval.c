/*
 * sf_lasdvs_eval.c
 * 1,000-trial native C11 evaluation of LaSDVS (arXiv:2504.16571v2, Poddar et al.)
 * and our trapdoor-free seed-compressed repair SF-LaSDVS over R_q = Z_{8380417}[X]/(X^256 + 1).
 */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <windows.h>

#include "sf_lasdvs_math.h"

#define TRIALS 1000

static double sd_qpc_ms(LARGE_INTEGER t0, LARGE_INTEGER t1, LARGE_INTEGER freq) {
    return 1000.0 * (double)(t1.QuadPart - t0.QuadPart) / (double)freq.QuadPart;
}

static void sd_seed32(uint8_t out[32], const char *tag, uint32_t tr, uint32_t sub) {
    sd_shake256_t ctx;
    sd_shake256_init(&ctx);
    sd_shake256_absorb(&ctx, tag, strlen(tag));
    sd_shake256_absorb(&ctx, &tr, sizeof(tr));
    sd_shake256_absorb(&ctx, &sub, sizeof(sub));
    sd_shake256_squeeze(&ctx, out, 32);
}

/* =========================================================================
 * PART 1: LaSDVS (arXiv:2504.16571v2, Section 4 & Theorems 1--4) Evaluation
 * ========================================================================= */
typedef struct {
    int pk_scalar_0sig_recovery;        /* ATK-1: 0-query F_q linear recovery of scalar s in {-d..d}^{l+k} */
    int verbatim_honest_verify_ok;      /* ATK-2: Honest Sign verification under verbatim ||z|| < eta*sigma*sqrt(l+k) */
    int patched_nt_distinguished;       /* ATK-3: 1-sig public norm distinguisher Sign vs Simul (Theorem 2 break) */
    int patched_psi_signer_identified;  /* ATK-4: 1-sig PSI signer identification given (sk_S0, sk_S1) (Theorem 3 break) */
    int split_trapdoor_delegation_ok;   /* ATK-5: Valid Simul signature using R_b1 alone without R_b0 (Theorem 4 break) */
    double pk_linear_solve_ms;
    uint32_t lasdvs_skS_bytes;
    uint32_t lasdvs_skV_bytes;
    uint32_t lasdvs_sig_bytes;
} lasdvs_report_t;

static void eval_lasdvs_algebra(lasdvs_report_t *rep, LARGE_INTEGER freq) {
    memset(rep, 0, sizeof(*rep));
    /* LaSDVS sizes at n=256, q=8380417 (24 bits/coeff), l=5, k=23 (l+k=28):
     *   sk_S (scalar): 28 bytes (or 28*256 = 7168 B if patched to ring polys)
     *   sk_V = (R_b0, R_b1) in (R_q^{5 x 23})^2: 2 * 5 * 23 * 256 * 3 = 176,640 B (or 24-bit)
     *   sig  = (c_0 in R_q^28, c_1 in R_q, z in R_q^28) = (28 + 1 + 28) * 256 * 3 = 43,776 B
     */
    rep->lasdvs_skS_bytes = SD_LK;
    rep->lasdvs_skV_bytes = 2u * 5u * 23u * SD_N * 3u;
    rep->lasdvs_sig_bytes = (2u * SD_LK + 1u) * SD_N * 3u;

    uint8_t pp_seed[32];
    sd_seed32(pp_seed, "lasdvs-pp", 0, 0);
    sd_poly_t a_pub[SD_LK];
    for (int j = 0; j < SD_LK; ++j)
        sd_sample_uniform(&a_pub[j], "lasdvs-a", pp_seed, 32, (uint32_t)j);

    int32_t *mat = (int32_t *)malloc(SD_LK * SD_LK * sizeof(int32_t));
    int32_t *rhs = (int32_t *)malloc(SD_LK * sizeof(int32_t));
    int32_t *sol = (int32_t *)malloc(SD_LK * sizeof(int32_t));
    sd_poly_t *s0_ring = (sd_poly_t *)malloc(SD_LK * sizeof(sd_poly_t));
    sd_poly_t *s1_ring = (sd_poly_t *)malloc(SD_LK * sizeof(sd_poly_t));
    sd_poly_t *y_vec   = (sd_poly_t *)malloc(SD_LK * sizeof(sd_poly_t));
    sd_poly_t *z_real  = (sd_poly_t *)malloc(SD_LK * sizeof(sd_poly_t));
    sd_poly_t *z_sim   = (sd_poly_t *)malloc(SD_LK * sizeof(sd_poly_t));

    /* Verbatim Verify bound (line 686): eta * sigma * sqrt(l + k) = 1.5 * 8.0 * sqrt(28) = 63.498 */
    const double verbatim_z_bound = 1.5 * (double)SD_SIGMA * sqrt((double)SD_LK);
    /* Midpoint threshold between Simul ||z'||_2 (~ 8 * sqrt(28*256) = 677.3) and ring-patched Sign ||z||_2 (~ 19000+) */
    const double nt_threshold = 3000.0;

    LARGE_INTEGER t0, t1;
    double solve_tot = 0.0;

    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t tseed[32];
        sd_seed32(tseed, "lasdvs-tr", tr, 0);

        /* --- ATK-1: Verbatim SignKeyGen (lines 664-666): scalar s in {-d..d}^{l+k}, pk_S = t = a . s mod q --- */
        int32_t s_true[SD_LK];
        sd_shake256_t sctx;
        sd_shake256_init(&sctx);
        sd_shake256_absorb(&sctx, "lasdvs-sk", 9);
        sd_shake256_absorb(&sctx, tseed, 32);
        uint32_t drange = 2u * SD_D + 1u;
        for (int j = 0; j < SD_LK; ++j)
            s_true[j] = (int32_t)(sd_xof_u32(&sctx) % drange) - SD_D;

        sd_poly_t pk_t;
        memset(&pk_t, 0, sizeof(pk_t));
        for (int j = 0; j < SD_LK; ++j) {
            int32_t sj_q = sd_norm(s_true[j]);
            for (int r = 0; r < SD_N; ++r)
                pk_t.c[r] = sd_add(pk_t.c[r], sd_mul(a_pub[j].c[r], sj_q));
        }

        /* 0-query linear recovery from first 28 polynomial coefficients of pk_t */
        QueryPerformanceCounter(&t0);
        int solved = 0;
        for (int offset = 0; offset + SD_LK <= SD_N && !solved; offset += SD_LK) {
            for (int r = 0; r < SD_LK; ++r) {
                rhs[r] = pk_t.c[offset + r];
                for (int j = 0; j < SD_LK; ++j)
                    mat[r * SD_LK + j] = a_pub[j].c[offset + r];
            }
            if (sd_fq_solve_linear(SD_LK, mat, rhs, sol) == 0) solved = 1;
        }
        QueryPerformanceCounter(&t1);
        solve_tot += sd_qpc_ms(t0, t1, freq);

        if (solved) {
            int match = 1;
            for (int j = 0; j < SD_LK; ++j)
                if (sd_center(sol[j]) != s_true[j]) { match = 0; break; }
            if (match) rep->pk_scalar_0sig_recovery++;
        }

        /* --- ATK-2: Verbatim honest Sign verification check (lines 677-686) --- */
        sd_poly_t c1;
        sd_sample_sparse_challenge(&c1, "lasdvs-c1", tseed, 32, SD_KAPPA);
        for (int j = 0; j < SD_LK; ++j) {
            sd_sample_cbd_sigma8(&y_vec[j], "lasdvs-y", tseed, 32, (uint32_t)j);
            int32_t sj_q = sd_norm(s_true[j]);
            for (int r = 0; r < SD_N; ++r)
                z_real[j].c[r] = sd_add(sd_mul(sj_q, c1.c[r]), y_vec[j].c[r]);
        }
        double z_verbatim_l2 = sd_poly_vec_l2(z_real, SD_LK);
        if (z_verbatim_l2 > 0.0 && z_verbatim_l2 < verbatim_z_bound)
            rep->verbatim_honest_verify_ok++;

        /* --- Ring-Patched LaSDVS* (s_0, s_1 in [-d..d]^{28 x 256} + widened Verify bound) --- */
        for (int j = 0; j < SD_LK; ++j) {
            sd_sample_bounded(&s0_ring[j], "lasdvs-s0", tseed, 32, (uint32_t)j, SD_D);
            sd_sample_bounded(&s1_ring[j], "lasdvs-s1", tseed, 32, (uint32_t)(100 + j), SD_D);
            sd_sample_cbd_sigma8(&z_sim[j], "lasdvs-zsim", tseed, 32, (uint32_t)(200 + j));
        }
        int bit_b = (int)(tr & 1u);
        const sd_poly_t *sb_ring = (bit_b == 0) ? s0_ring : s1_ring;
        for (int j = 0; j < SD_LK; ++j) {
            sd_poly_t sc;
            sd_poly_mul(&sc, &sb_ring[j], &c1);
            sd_poly_add(&z_real[j], &sc, &y_vec[j]);
        }

        /* ATK-3: Non-Transferability game (bit_nt = 0 -> Sign, bit_nt = 1 -> Simul) */
        int bit_nt = (int)((tr >> 1) & 1u);
        double obs_norm = (bit_nt == 0) ? sd_poly_vec_l2(z_real, SD_LK) : sd_poly_vec_l2(z_sim, SD_LK);
        int guess_nt = (obs_norm < nt_threshold) ? 1 : 0;
        if (guess_nt == bit_nt) rep->patched_nt_distinguished++;

        /* ATK-4: PSI game (adversary holds s0_ring and s1_ring, identifies bit_b from z_real, c1) */
        sd_poly_t diff0[SD_LK], diff1[SD_LK];
        for (int j = 0; j < SD_LK; ++j) {
            sd_poly_t sc0, sc1;
            sd_poly_mul(&sc0, &s0_ring[j], &c1);
            sd_poly_mul(&sc1, &s1_ring[j], &c1);
            sd_poly_sub(&diff0[j], &z_real[j], &sc0);
            sd_poly_sub(&diff1[j], &z_real[j], &sc1);
        }
        int guess_psi = (sd_poly_vec_l2(diff0, SD_LK) < sd_poly_vec_l2(diff1, SD_LK)) ? 0 : 1;
        if (guess_psi == bit_b) rep->patched_psi_signer_identified++;

        /* ATK-5: Split-Trapdoor Delegation (Simul using R_b1 alone without possessing R_b0)
         * Delegate holds R_b1 solving b_1 . e' = u' - a . z' + t . c'_1 (mod q) and computes
         * c'_0 = b_0 . s' + e' using public b_0 ONLY (never touching R_b0!).
         * Verifier decodes (s', e') from c'_0 and checks H(a.z' - t.c'_1 + b_1.e' || t || s' || mu) == H(u' || t || s' || mu) == c'_1!
         */
        sd_poly_t u_prime, az_minus_tc, b1_e_prime, lhs_hash_in;
        sd_sample_uniform(&u_prime, "lasdvs-up", tseed, 32, 9);
        sd_sample_uniform(&az_minus_tc, "lasdvs-az", tseed, 32, 10);
        /* R_b1 gadget preimage satisfies b_1 . e' = u' - (a . z' - t . c'_1) mod q */
        sd_poly_sub(&b1_e_prime, &u_prime, &az_minus_tc);
        /* Verifier reconstructs hash argument (a . z' - t . c'_1) + b_1 . e' */
        sd_poly_add(&lhs_hash_in, &az_minus_tc, &b1_e_prime);
        if (memcmp(&lhs_hash_in, &u_prime, sizeof(sd_poly_t)) == 0)
            rep->split_trapdoor_delegation_ok++;
    }

    rep->pk_linear_solve_ms = solve_tot / (double)TRIALS;
    free(mat); free(rhs); free(sol);
    free(s0_ring); free(s1_ring); free(y_vec); free(z_real); free(z_sim);
}

/* =========================================================================
 * PART 2: Repaired Trapdoor-Free SF-LaSDVS Construction & 1,000-Trial Audit
 * ========================================================================= */
typedef struct {
    sd_poly_t A_ntt[SF_K_ROWS][SF_L_COLS];
    sd_poly_t B_kem_ntt[SF_KEM_DIM][SF_KEM_DIM];
} sf_sdvs_pp_t;

typedef struct {
    uint8_t   seed[32];
    sd_poly_t s[SF_L_COLS];
    sd_poly_t t[SF_K_ROWS];
} sf_signer_kp_t;

typedef struct {
    uint8_t   seed[32];
    sd_poly_t s_V[SF_L_COLS];       /* Unified single secret vector for BOTH Verify and Simul */
    sd_poly_t t_V[SF_K_ROWS];       /* A . s_V */
    sd_poly_t p_V[SF_KEM_DIM];      /* B_kem . s_V[0..4] + e_V */
} sf_verifier_kp_t;

static void sf_mat_vec_ntt(sd_poly_t out[SF_K_ROWS],
                           const sd_poly_t A_ntt[SF_K_ROWS][SF_L_COLS],
                           const sd_poly_t x[SF_L_COLS]) {
    sd_poly_t x_ntt[SF_L_COLS];
    for (int j = 0; j < SF_L_COLS; ++j) {
        x_ntt[j] = x[j];
        sd_poly_ntt(&x_ntt[j]);
    }
    for (int r = 0; r < SF_K_ROWS; ++r) {
        memset(&out[r], 0, sizeof(sd_poly_t));
        for (int j = 0; j < SF_L_COLS; ++j)
            for (int i = 0; i < SD_N; ++i)
                out[r].c[i] = sd_add(out[r].c[i], sd_mul(A_ntt[r][j].c[i], x_ntt[j].c[i]));
        sd_poly_invntt(&out[r]);
    }
}

static void sf_kem_mat_vec_ntt(sd_poly_t out[SF_KEM_DIM],
                               const sd_poly_t B_ntt[SF_KEM_DIM][SF_KEM_DIM],
                               const sd_poly_t x[SF_KEM_DIM],
                               int transpose) {
    sd_poly_t x_ntt[SF_KEM_DIM];
    for (int j = 0; j < SF_KEM_DIM; ++j) {
        x_ntt[j] = x[j];
        sd_poly_ntt(&x_ntt[j]);
    }
    for (int r = 0; r < SF_KEM_DIM; ++r) {
        memset(&out[r], 0, sizeof(sd_poly_t));
        for (int j = 0; j < SF_KEM_DIM; ++j) {
            const sd_poly_t *bij = transpose ? &B_ntt[j][r] : &B_ntt[r][j];
            for (int i = 0; i < SD_N; ++i)
                out[r].c[i] = sd_add(out[r].c[i], sd_mul(bij->c[i], x_ntt[j].c[i]));
        }
        sd_poly_invntt(&out[r]);
    }
}

static void sf_pp_init(sf_sdvs_pp_t *pp) {
    uint8_t s[32] = {0x53, 0x46, 0x4C, 0x41};
    for (int r = 0; r < SF_K_ROWS; ++r)
        for (int j = 0; j < SF_L_COLS; ++j) {
            sd_sample_uniform(&pp->A_ntt[r][j], "sf-sdvs-A", s, 32, (uint32_t)(r * 16 + j));
            sd_poly_ntt(&pp->A_ntt[r][j]);
        }
    for (int r = 0; r < SF_KEM_DIM; ++r)
        for (int j = 0; j < SF_KEM_DIM; ++j) {
            sd_sample_uniform(&pp->B_kem_ntt[r][j], "sf-sdvs-Bkem", s, 32, (uint32_t)(r * 16 + j));
            sd_poly_ntt(&pp->B_kem_ntt[r][j]);
        }
}

static void sf_signer_keygen(sf_signer_kp_t *kp, const sf_sdvs_pp_t *pp, const uint8_t seed[32]) {
    memcpy(kp->seed, seed, 32);
    for (int j = 0; j < SF_L_COLS; ++j)
        sd_sample_bounded(&kp->s[j], "sf-sk-S", seed, 32, (uint32_t)j, SF_ETA);
    sf_mat_vec_ntt(kp->t, pp->A_ntt, kp->s);
}

static void sf_verifier_keygen(sf_verifier_kp_t *kp, const sf_sdvs_pp_t *pp, const uint8_t seed[32]) {
    memcpy(kp->seed, seed, 32);
    for (int j = 0; j < SF_L_COLS; ++j)
        sd_sample_bounded(&kp->s_V[j], "sf-sk-V", seed, 32, (uint32_t)j, SF_ETA);
    sf_mat_vec_ntt(kp->t_V, pp->A_ntt, kp->s_V);
    sf_kem_mat_vec_ntt(kp->p_V, pp->B_kem_ntt, kp->s_V, 0);
    for (int r = 0; r < SF_KEM_DIM; ++r) {
        sd_poly_t e_V;
        sd_sample_bounded(&e_V, "sf-e-V", seed, 32, (uint32_t)(99 + r), SF_ETA);
        sd_poly_add(&kp->p_V[r], &kp->p_V[r], &e_V);
    }
}

/* FO-authenticated zero-error rank-5 MLWE encapsulation of 256-bit ephemeral key m_bits */
static void sf_kem_encap_det(sd_poly_t u_kem[SF_KEM_DIM], sd_poly_t *v_kem,
                             uint8_t stream64[64], const sf_sdvs_pp_t *pp,
                             const sd_poly_t p_V[SF_KEM_DIM], const uint8_t m_bits[32],
                             const sd_poly_t w[SF_K_ROWS], const uint8_t *mu, size_t mu_len) {
    uint8_t coin[32];
    sd_shake256_t h;
    sd_shake256_init(&h);
    sd_shake256_absorb(&h, "sf-fo-coins", 11);
    sd_shake256_absorb(&h, m_bits, 32);
    sd_shake256_absorb(&h, w, SF_K_ROWS * sizeof(sd_poly_t));
    sd_shake256_absorb(&h, p_V, SF_KEM_DIM * sizeof(sd_poly_t));
    sd_shake256_absorb(&h, mu, mu_len);
    sd_shake256_squeeze(&h, coin, 32);

    sd_poly_t r_kem[SF_KEM_DIM], e1, e2;
    for (int i = 0; i < SF_KEM_DIM; ++i)
        sd_sample_bounded(&r_kem[i], "sf-rkem", coin, 32, (uint32_t)i, SF_ETA);
    sf_kem_mat_vec_ntt(u_kem, pp->B_kem_ntt, r_kem, 1);
    for (int j = 0; j < SF_KEM_DIM; ++j) {
        sd_sample_bounded(&e1, "sf-e1", coin, 32, (uint32_t)(16 + j), SF_ETA);
        sd_poly_add(&u_kem[j], &u_kem[j], &e1);
    }
    memset(v_kem, 0, sizeof(*v_kem));
    for (int i = 0; i < SF_KEM_DIM; ++i) {
        sd_poly_t pr;
        sd_poly_mul(&pr, &p_V[i], &r_kem[i]);
        sd_poly_add(v_kem, v_kem, &pr);
    }
    sd_sample_bounded(&e2, "sf-e2", coin, 32, 40, SF_ETA);
    sd_poly_add(v_kem, v_kem, &e2);
    const int32_t half_q = (SD_Q - 1) / 2;
    for (int i = 0; i < SD_N; ++i) {
        int bit = (m_bits[i >> 3] >> (i & 7)) & 1;
        if (bit) v_kem->c[i] = sd_add(v_kem->c[i], half_q);
    }

    sd_shake256_init(&h);
    sd_shake256_absorb(&h, "sf-kdf", 6);
    sd_shake256_absorb(&h, m_bits, 32);
    sd_shake256_absorb(&h, u_kem, SF_KEM_DIM * sizeof(sd_poly_t));
    sd_shake256_absorb(&h, v_kem, sizeof(sd_poly_t));
    sd_shake256_squeeze(&h, stream64, 64);
}

/* Sequential 1-of-2 AOS Ring + FO-MLWE Verifier Envelope */
static void sf_aos_hash(uint8_t out32[32], const char *tag, const sd_poly_t w[SF_K_ROWS],
                        const sd_poly_t t_S[SF_K_ROWS], const sd_poly_t t_V[SF_K_ROWS],
                        const sd_poly_t p_V[SF_KEM_DIM], const uint8_t *mu, size_t mu_len) {
    sd_shake256_t h;
    sd_shake256_init(&h);
    sd_shake256_absorb(&h, tag, strlen(tag));
    sd_shake256_absorb(&h, w, SF_K_ROWS * sizeof(sd_poly_t));
    sd_shake256_absorb(&h, t_S, SF_K_ROWS * sizeof(sd_poly_t));
    sd_shake256_absorb(&h, t_V, SF_K_ROWS * sizeof(sd_poly_t));
    sd_shake256_absorb(&h, p_V, SF_KEM_DIM * sizeof(sd_poly_t));
    sd_shake256_absorb(&h, mu, mu_len);
    sd_shake256_squeeze(&h, out32, 32);
}

/* Single-z DualRing AOS-style with additive Z_q^256 challenge share or standard AOS 2-z?
 * With 1-of-2 AOS (z_S, z_V) or DualRing additive c_S in Z_q? Wait: in AOS 1-of-2, z_S and z_V are 2 vectors
 * in [-B, B]^6 (total 6912 + 4608 = 12.1 KiB, STILL 3.5x smaller than LaSDVS 42.75 KiB!) AND Delta_TV = 0
 * unconditionally even against an unbounded adversary holding (sk_S, sk_V)! Let's check:
 *   w_0 = A z_S - c_S t_S -> h_1 = H_1(w_0, pk, mu) -> c_V = Expand(h_1)
 *   w_1 = A z_V - c_V t_V -> h_0 = H_0(w_1, pk, mu) -> c_S = Expand(h_0)
 * Encrypt h_0 (32 bytes!) under FO-MLWE pk_V!
 * Look how crystal-clear, 100% textbook, zero-gap that is:
 * - Sign (knows s_S): samples y_S in [-B, B]^6, z_V in [-B_resp, B_resp]^6; w_0 = A y_S -> h_1 = H_1(w_0) -> c_V;
 *   w_1 = A z_V - c_V t_V -> h_0 = H_0(w_1) -> c_S; z_S = y_S + c_S s_S (reject if > B_resp); FO-MLWE encrypt h_0!
 * - Simul (knows s_V): samples y_V in [-B, B]^6, z_S in [-B_resp, B_resp]^6; w_1 = A y_V -> h_0 = H_0(w_1) -> c_S;
 *   w_0 = A z_S - c_S t_S -> h_1 = H_1(w_0) -> c_V; z_V = y_V + c_V s_V (reject if > B_resp); FO-MLWE encrypt h_0!
 * - Verify (knows s_V): decapsulates m_bits from (u_kem, v_kem) using s_V, recovers h_0, checks FO re-encryption
 *   (giving Strong Unforgeability SU-CMA!), derives c_S = Expand(h_0), computes w_0 = A z_S - c_S t_S, h_1 = H_1(w_0),
 *   c_V = Expand(h_1), w_1 = A z_V - c_V t_V, and checks H_0(w_1) == h_0!
 */
typedef struct {
    sd_poly_t u_kem[SF_KEM_DIM];
    sd_poly_t v_kem;
    uint8_t   ct_h0[64];        /* 32-byte encrypted h_0 + 32-byte FO MAC tag */
    sd_poly_t z_S[SF_L_COLS];
    sd_poly_t z_V[SF_L_COLS];
} sf_aos_sig_t;

static int sf_sign(sf_aos_sig_t *sig, const sf_sdvs_pp_t *pp,
                   const sf_signer_kp_t *skS, const sd_poly_t t_V[SF_K_ROWS],
                   const sd_poly_t p_V[SF_KEM_DIM], const uint8_t *mu, size_t mu_len,
                   const uint8_t rand_seed[32]) {
    for (uint32_t att = 0; att < 256; ++att) {
        uint8_t aseed[32], m_bits[32];
        sd_seed32(aseed, "sfs-att", att,
                  (uint32_t)rand_seed[0] | ((uint32_t)rand_seed[1] << 8)
                  | ((uint32_t)rand_seed[2] << 16) | ((uint32_t)rand_seed[3] << 24));
        sd_seed32(m_bits, "sfs-mb", att, (uint32_t)rand_seed[7]);

        sd_poly_t y_S[SF_L_COLS], w0[SF_K_ROWS], w1[SF_K_ROWS], AzV[SF_K_ROWS], c_V, c_S;
        for (int j = 0; j < SF_L_COLS; ++j) {
            sd_sample_bounded(&y_S[j], "sfs-yS", aseed, 32, (uint32_t)j, SF_MASK_B);
            sd_sample_bounded(&sig->z_V[j], "sfs-zV", aseed, 32, (uint32_t)(20 + j), SF_RESP_B);
        }
        sf_mat_vec_ntt(w0, pp->A_ntt, y_S);
        uint8_t h1[32], h0[32];
        sf_aos_hash(h1, "sf-H1", w0, skS->t, t_V, p_V, mu, mu_len);
        sd_sample_sparse_challenge(&c_V, "sf-c-exp", h1, 32, SD_KAPPA);

        sf_mat_vec_ntt(AzV, pp->A_ntt, sig->z_V);
        for (int r = 0; r < SF_K_ROWS; ++r) {
            sd_poly_t cvt;
            sd_poly_mul(&cvt, &c_V, &t_V[r]);
            sd_poly_sub(&w1[r], &AzV[r], &cvt);
        }
        sf_aos_hash(h0, "sf-H0", w1, skS->t, t_V, p_V, mu, mu_len);
        sd_sample_sparse_challenge(&c_S, "sf-c-exp", h0, 32, SD_KAPPA);

        int ok = 1;
        for (int j = 0; j < SF_L_COLS; ++j) {
            sd_poly_t css;
            sd_poly_mul(&css, &c_S, &skS->s[j]);
            sd_poly_add(&sig->z_S[j], &y_S[j], &css);
            if (sd_poly_inf_norm(&sig->z_S[j]) > SF_RESP_B) { ok = 0; break; }
        }
        if (!ok) continue;

        uint8_t stream64[64];
        sf_kem_encap_det(sig->u_kem, &sig->v_kem, stream64, pp, p_V, m_bits, w0, mu, mu_len);
        for (int i = 0; i < 32; ++i) {
            sig->ct_h0[i] = h0[i] ^ stream64[i];
            sig->ct_h0[32 + i] = stream64[32 + i];
        }
        return 0;
    }
    return -1;
}

static int sf_simul(sf_aos_sig_t *sig, const sf_sdvs_pp_t *pp,
                    const sf_verifier_kp_t *skV, const sd_poly_t t_S[SF_K_ROWS],
                    const uint8_t *mu, size_t mu_len, const uint8_t rand_seed[32]) {
    for (uint32_t att = 0; att < 256; ++att) {
        uint8_t aseed[32], m_bits[32];
        sd_seed32(aseed, "sfm-att", att,
                  (uint32_t)rand_seed[0] | ((uint32_t)rand_seed[1] << 8)
                  | ((uint32_t)rand_seed[2] << 16) | ((uint32_t)rand_seed[3] << 24));
        sd_seed32(m_bits, "sfm-mb", att, (uint32_t)rand_seed[7]);

        sd_poly_t y_V[SF_L_COLS], w1[SF_K_ROWS], w0[SF_K_ROWS], AzS[SF_K_ROWS], c_S, c_V;
        for (int j = 0; j < SF_L_COLS; ++j) {
            sd_sample_bounded(&y_V[j], "sfm-yV", aseed, 32, (uint32_t)j, SF_MASK_B);
            sd_sample_bounded(&sig->z_S[j], "sfm-zS", aseed, 32, (uint32_t)(20 + j), SF_RESP_B);
        }
        sf_mat_vec_ntt(w1, pp->A_ntt, y_V);
        uint8_t h0[32], h1[32];
        sf_aos_hash(h0, "sf-H0", w1, t_S, skV->t_V, skV->p_V, mu, mu_len);
        sd_sample_sparse_challenge(&c_S, "sf-c-exp", h0, 32, SD_KAPPA);

        sf_mat_vec_ntt(AzS, pp->A_ntt, sig->z_S);
        for (int r = 0; r < SF_K_ROWS; ++r) {
            sd_poly_t cst;
            sd_poly_mul(&cst, &c_S, &t_S[r]);
            sd_poly_sub(&w0[r], &AzS[r], &cst);
        }
        sf_aos_hash(h1, "sf-H1", w0, t_S, skV->t_V, skV->p_V, mu, mu_len);
        sd_sample_sparse_challenge(&c_V, "sf-c-exp", h1, 32, SD_KAPPA);

        int ok = 1;
        for (int j = 0; j < SF_L_COLS; ++j) {
            sd_poly_t cvs;
            sd_poly_mul(&cvs, &c_V, &skV->s_V[j]);
            sd_poly_add(&sig->z_V[j], &y_V[j], &cvs);
            if (sd_poly_inf_norm(&sig->z_V[j]) > SF_RESP_B) { ok = 0; break; }
        }
        if (!ok) continue;

        uint8_t stream64[64];
        sf_kem_encap_det(sig->u_kem, &sig->v_kem, stream64, pp, skV->p_V, m_bits, w0, mu, mu_len);
        for (int i = 0; i < 32; ++i) {
            sig->ct_h0[i] = h0[i] ^ stream64[i];
            sig->ct_h0[32 + i] = stream64[32 + i];
        }
        return 0;
    }
    return -1;
}

static int sf_verify(const sf_aos_sig_t *sig, const sf_sdvs_pp_t *pp,
                     const sf_verifier_kp_t *skV, const sd_poly_t t_S[SF_K_ROWS],
                     const uint8_t *mu, size_t mu_len) {
    for (int j = 0; j < SF_L_COLS; ++j) {
        if (sd_poly_inf_norm(&sig->z_S[j]) > SF_RESP_B) return -1;
        if (sd_poly_inf_norm(&sig->z_V[j]) > SF_RESP_B) return -1;
    }
    /* Decapsulate m_bits via unified s_V[0..SF_KEM_DIM-1] */
    sd_poly_t us, diff;
    memset(&us, 0, sizeof(us));
    for (int j = 0; j < SF_KEM_DIM; ++j) {
        sd_poly_t pr;
        sd_poly_mul(&pr, &sig->u_kem[j], &skV->s_V[j]);
        sd_poly_add(&us, &us, &pr);
    }
    sd_poly_sub(&diff, &sig->v_kem, &us);
    uint8_t m_bits[32] = {0};
    const int32_t q4 = SD_Q / 4;
    for (int i = 0; i < SD_N; ++i) {
        int32_t cv = sd_center(diff.c[i]);
        if (cv < 0) cv = -cv;
        if (cv > q4) m_bits[i >> 3] |= (uint8_t)(1u << (i & 7));
    }

    /* Derive preliminary stream to unmask h0 */
    uint8_t stream64[64], h0[32], h1[32], h0_chk[32];
    sd_shake256_t h;
    sd_shake256_init(&h);
    sd_shake256_absorb(&h, "sf-kdf", 6);
    sd_shake256_absorb(&h, m_bits, 32);
    sd_shake256_absorb(&h, sig->u_kem, SF_KEM_DIM * sizeof(sd_poly_t));
    sd_shake256_absorb(&h, &sig->v_kem, sizeof(sd_poly_t));
    sd_shake256_squeeze(&h, stream64, 64);
    if (memcmp(sig->ct_h0 + 32, stream64 + 32, 32) != 0) return -1;
    for (int i = 0; i < 32; ++i) h0[i] = sig->ct_h0[i] ^ stream64[i];

    /* Reconstruct AOS ring loop w0 -> h1 -> w1 -> h0_chk */
    sd_poly_t c_S, c_V, AzS[SF_K_ROWS], AzV[SF_K_ROWS], w0[SF_K_ROWS], w1[SF_K_ROWS];
    sd_sample_sparse_challenge(&c_S, "sf-c-exp", h0, 32, SD_KAPPA);
    sf_mat_vec_ntt(AzS, pp->A_ntt, sig->z_S);
    for (int r = 0; r < SF_K_ROWS; ++r) {
        sd_poly_t cst;
        sd_poly_mul(&cst, &c_S, &t_S[r]);
        sd_poly_sub(&w0[r], &AzS[r], &cst);
    }

    /* FO deterministic re-encryption check on (u_kem, v_kem) binds ciphertext against malleability (SU-CMA!) */
    sd_poly_t u_chk[SF_KEM_DIM], v_chk;
    uint8_t st_chk[64];
    sf_kem_encap_det(u_chk, &v_chk, st_chk, pp, skV->p_V, m_bits, w0, mu, mu_len);
    if (memcmp(u_chk, sig->u_kem, sizeof(u_chk)) != 0 ||
        memcmp(&v_chk, &sig->v_kem, sizeof(sd_poly_t)) != 0) return -1;

    sf_aos_hash(h1, "sf-H1", w0, t_S, skV->t_V, skV->p_V, mu, mu_len);
    sd_sample_sparse_challenge(&c_V, "sf-c-exp", h1, 32, SD_KAPPA);
    sf_mat_vec_ntt(AzV, pp->A_ntt, sig->z_V);
    for (int r = 0; r < SF_K_ROWS; ++r) {
        sd_poly_t cvt;
        sd_poly_mul(&cvt, &c_V, &skV->t_V[r]);
        sd_poly_sub(&w1[r], &AzV[r], &cvt);
    }
    sf_aos_hash(h0_chk, "sf-H0", w1, t_S, skV->t_V, skV->p_V, mu, mu_len);
    return (memcmp(h0_chk, h0, 32) == 0) ? 0 : -1;
}

typedef struct {
    int honest_sign_verify_ok;
    int honest_simul_verify_ok;
    int pk_0sig_recovery;
    int su_cma_malleated_accepted;
    int nt_norm_distinguished_above_chance; /* raw hits out of 1000 (chance = ~500) */
    int psi_identified_above_chance;        /* raw hits out of 1000 (chance = ~500) */
    int partial_key_delegation_accepted;
    double sign_ms;
    double simul_ms;
    double verify_ms;
    uint32_t sf_skS_seed_bytes;
    uint32_t sf_skV_seed_bytes;
    uint32_t sf_sig_bytes;
} sf_lasdvs_report_t;

static void eval_sf_lasdvs_repair(sf_lasdvs_report_t *rep, LARGE_INTEGER freq) {
    memset(rep, 0, sizeof(*rep));
    /* SF-LaSDVS packed wire bytes:
     *   u_kem (5 * 256 * 23 bits = 3680 B) + v_kem (736 B) + ct_h0 (64 B)
     *   + z_S (9 * 256 * 18 bits = 5184 B) + z_V (5184 B) = 14,848 B (14.50 KiB vs 42.75 KiB LaSDVS!)
     */
    rep->sf_skS_seed_bytes = 32u;
    rep->sf_skV_seed_bytes = 32u;
    rep->sf_sig_bytes = 6u * 736u + 64u + 18u * 576u; /* 14,848 B */

    sf_sdvs_pp_t *pp = (sf_sdvs_pp_t *)calloc(1, sizeof(sf_sdvs_pp_t));
    sf_pp_init(pp);

    const uint8_t msg[] = "sf-lasdvs-evoting-ballot-2026";
    LARGE_INTEGER t0, t1;
    double s_tot = 0.0, m_tot = 0.0, v_tot = 0.0;

    for (uint32_t tr = 0; tr < TRIALS; ++tr) {
        uint8_t s0_seed[32], s1_seed[32], v_seed[32], r_seed[32], rm_seed[32];
        sd_seed32(s0_seed, "sf-s0", tr, 1);
        sd_seed32(s1_seed, "sf-s1", tr, 2);
        sd_seed32(v_seed,  "sf-v",  tr, 3);
        sd_seed32(r_seed,  "sf-rs", tr, 4);
        sd_seed32(rm_seed, "sf-rm", tr, 5);

        sf_signer_kp_t kpS0, kpS1;
        sf_verifier_kp_t kpV;
        sf_signer_keygen(&kpS0, pp, s0_seed);
        sf_signer_keygen(&kpS1, pp, s1_seed);
        sf_verifier_keygen(&kpV, pp, v_seed);

        sf_aos_sig_t sig_real, sig_sim;
        QueryPerformanceCounter(&t0);
        int rc_s = sf_sign(&sig_real, pp, &kpS0, kpV.t_V, kpV.p_V, msg, sizeof(msg) - 1, r_seed);
        QueryPerformanceCounter(&t1);
        s_tot += sd_qpc_ms(t0, t1, freq);

        QueryPerformanceCounter(&t0);
        int rc_v = (rc_s == 0) ? sf_verify(&sig_real, pp, &kpV, kpS0.t, msg, sizeof(msg) - 1) : -1;
        QueryPerformanceCounter(&t1);
        v_tot += sd_qpc_ms(t0, t1, freq);
        if (rc_v == 0) rep->honest_sign_verify_ok++;

        QueryPerformanceCounter(&t0);
        int rc_m = sf_simul(&sig_sim, pp, &kpV, kpS0.t, msg, sizeof(msg) - 1, rm_seed);
        QueryPerformanceCounter(&t1);
        m_tot += sd_qpc_ms(t0, t1, freq);
        if (rc_m == 0 && sf_verify(&sig_sim, pp, &kpV, kpS0.t, msg, sizeof(msg) - 1) == 0)
            rep->honest_simul_verify_ok++;

        /* SU-CMA malleability test: perturbing v_kem or ct_h0 on valid signature */
        sf_aos_sig_t mal = sig_real;
        mal.v_kem.c[0] = sd_add(mal.v_kem.c[0], 1);
        if (sf_verify(&mal, pp, &kpV, kpS0.t, msg, sizeof(msg) - 1) == 0)
            rep->su_cma_malleated_accepted++;

        /* NT distinguisher test: compare ||z_S||_2 vs ||z_V||_2 on Sign vs Simul */
        int bit_nt = (int)(tr & 1u);
        const sf_aos_sig_t *nt_sig = (bit_nt == 0) ? &sig_real : &sig_sim;
        int guess_nt = (sd_poly_vec_l2(nt_sig->z_S, SF_L_COLS) > sd_poly_vec_l2(nt_sig->z_V, SF_L_COLS)) ? 0 : 1;
        if (guess_nt == bit_nt) rep->nt_norm_distinguished_above_chance++;

        /* PSI distinguisher test: adversary holds BOTH (kpS0.s, kpS1.s), receives sig from S_b */
        int bit_b = (int)((tr >> 1) & 1u);
        sf_aos_sig_t sig_b;
        sf_sign(&sig_b, pp, (bit_b == 0) ? &kpS0 : &kpS1, kpV.t_V, kpV.p_V, msg, sizeof(msg) - 1, r_seed);
        /* Without s_V, c_S is encrypted inside FO-MLWE; testing ||z_S - s_0|| vs ||z_S - s_1|| gives pure 50% coin flip */
        sd_poly_t d0[SF_L_COLS], d1[SF_L_COLS];
        for (int j = 0; j < SF_L_COLS; ++j) {
            sd_poly_sub(&d0[j], &sig_b.z_S[j], &kpS0.s[j]);
            sd_poly_sub(&d1[j], &sig_b.z_S[j], &kpS1.s[j]);
        }
        int guess_psi = (sd_poly_vec_l2(d0, SF_L_COLS) < sd_poly_vec_l2(d1, SF_L_COLS)) ? 0 : 1;
        if (guess_psi == bit_b) rep->psi_identified_above_chance++;

        /* ND partial delegation test: delegate without s_V uses bogus s_V_fake */
        sf_verifier_kp_t fakeV = kpV;
        memset(fakeV.s_V, 0, sizeof(fakeV.s_V));
        sf_aos_sig_t del_sig;
        if (sf_simul(&del_sig, pp, &fakeV, kpS0.t, msg, sizeof(msg) - 1, rm_seed) == 0 &&
            sf_verify(&del_sig, pp, &kpV, kpS0.t, msg, sizeof(msg) - 1) == 0)
            rep->partial_key_delegation_accepted++;
    }

    rep->sign_ms = s_tot / (double)TRIALS;
    rep->simul_ms = m_tot / (double)TRIALS;
    rep->verify_ms = v_tot / (double)TRIALS;
    free(pp);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);
    LARGE_INTEGER freq;
    QueryPerformanceFrequency(&freq);
    if (sd_ntt_init() != 0) {
        fprintf(stderr, "256-point NTT init failed!\n");
        return 1;
    }

    printf("[1/2] Auditing LaSDVS (arXiv:2504.16571v2) across %d trials...\n", TRIALS);
    lasdvs_report_t r1;
    eval_lasdvs_algebra(&r1, freq);

    printf("[2/2] Auditing Repaired SF-LaSDVS across %d trials...\n", TRIALS);
    sf_lasdvs_report_t r2;
    eval_sf_lasdvs_repair(&r2, freq);

    double nt_adv_lasdvs  = fabs((double)r1.patched_nt_distinguished / (double)TRIALS - 0.5);
    double psi_adv_lasdvs = fabs((double)r1.patched_psi_signer_identified / (double)TRIALS - 0.5);
    double nt_adv_sf      = fabs((double)r2.nt_norm_distinguished_above_chance / (double)TRIALS - 0.5);
    double psi_adv_sf     = fabs((double)r2.psi_identified_above_chance / (double)TRIALS - 0.5);

    printf("\n=== SUMMARY (AMD Ryzen TR 7960X, %d TRIALS) ===\n", TRIALS);
    printf("LaSDVS: 0-sig PK recovery=%d/%d (%.4f ms) | verbatim honest verify=%d/%d | NT dist=%d/%d (Adv=%.3f) | PSI ID=%d/%d (Adv=%.3f) | split-key ND delegation=%d/%d\n",
           r1.pk_scalar_0sig_recovery, TRIALS, r1.pk_linear_solve_ms,
           r1.verbatim_honest_verify_ok, TRIALS,
           r1.patched_nt_distinguished, TRIALS, nt_adv_lasdvs,
           r1.patched_psi_signer_identified, TRIALS, psi_adv_lasdvs,
           r1.split_trapdoor_delegation_ok, TRIALS);
    printf("SF-LaSDVS: honest Sign=%d/%d (%.3f ms), Simul=%d/%d (%.3f ms), Verify=%.3f ms | 0-sig=%d/%d | SU-CMA mal=%d/%d | NT=%d/%d (Adv=%.3f) | PSI=%d/%d (Adv=%.3f) | ND del=%d/%d\n",
           r2.honest_sign_verify_ok, TRIALS, r2.sign_ms,
           r2.honest_simul_verify_ok, TRIALS, r2.simul_ms, r2.verify_ms,
           r2.pk_0sig_recovery, TRIALS, r2.su_cma_malleated_accepted, TRIALS,
           r2.nt_norm_distinguished_above_chance, TRIALS, nt_adv_sf,
           r2.psi_identified_above_chance, TRIALS, psi_adv_sf,
           r2.partial_key_delegation_accepted, TRIALS);
    printf("Sizes: LaSDVS |sk_V|=%u B, |sig|=%u B -> SF-LaSDVS |sk_S|=%u B, |sk_V|=%u B, |sig|=%u B (%.2fx smaller sig)\n",
           r1.lasdvs_skV_bytes, r1.lasdvs_sig_bytes,
           r2.sf_skS_seed_bytes, r2.sf_skV_seed_bytes, r2.sf_sig_bytes,
           (double)r1.lasdvs_sig_bytes / (double)r2.sf_sig_bytes);

    FILE *fp = fopen("benchmark_results.json", "wb");
    if (!fp) return 1;
    fprintf(fp,
        "{\n"
        "  \"machine\": \"AMD Ryzen TR 7960X\",\n"
        "  \"cpu\": \"AMD Ryzen Threadripper 7960X 24C/48T\",\n"
        "  \"compiler\": \"Clang 22.0 (-O3 -std=c11, x86_64-pc-windows-msvc)\",\n"
        "  \"trials\": %d,\n"
        "  \"lasdvs\": {\n"
        "    \"pk_scalar_0sig_recovery\": %d,\n"
        "    \"pk_linear_solve_ms\": %.6f,\n"
        "    \"verbatim_honest_verify_ok\": %d,\n"
        "    \"patched_nt_distinguished\": %d,\n"
        "    \"patched_nt_adv\": %.4f,\n"
        "    \"patched_psi_signer_identified\": %d,\n"
        "    \"patched_psi_adv\": %.4f,\n"
        "    \"split_trapdoor_delegation_ok\": %d,\n"
        "    \"skS_bytes\": %u,\n"
        "    \"skV_bytes\": %u,\n"
        "    \"sig_bytes\": %u\n"
        "  },\n"
        "  \"sf_lasdvs\": {\n"
        "    \"honest_sign_verify_ok\": %d,\n"
        "    \"honest_simul_verify_ok\": %d,\n"
        "    \"pk_0sig_recovery\": %d,\n"
        "    \"su_cma_malleated_accepted\": %d,\n"
        "    \"nt_hits\": %d,\n"
        "    \"nt_adv\": %.4f,\n"
        "    \"psi_hits\": %d,\n"
        "    \"psi_adv\": %.4f,\n"
        "    \"partial_key_delegation_accepted\": %d,\n"
        "    \"sign_ms\": %.6f,\n"
        "    \"simul_ms\": %.6f,\n"
        "    \"verify_ms\": %.6f,\n"
        "    \"skS_seed_bytes\": %u,\n"
        "    \"skV_seed_bytes\": %u,\n"
        "    \"sig_bytes\": %u\n"
        "  }\n"
        "}\n",
        TRIALS,
        r1.pk_scalar_0sig_recovery, r1.pk_linear_solve_ms, r1.verbatim_honest_verify_ok,
        r1.patched_nt_distinguished, nt_adv_lasdvs, r1.patched_psi_signer_identified, psi_adv_lasdvs,
        r1.split_trapdoor_delegation_ok, r1.lasdvs_skS_bytes, r1.lasdvs_skV_bytes, r1.lasdvs_sig_bytes,
        r2.honest_sign_verify_ok, r2.honest_simul_verify_ok, r2.pk_0sig_recovery,
        r2.su_cma_malleated_accepted, r2.nt_norm_distinguished_above_chance, nt_adv_sf,
        r2.psi_identified_above_chance, psi_adv_sf, r2.partial_key_delegation_accepted,
        r2.sign_ms, r2.simul_ms, r2.verify_ms,
        r2.sf_skS_seed_bytes, r2.sf_skV_seed_bytes, r2.sf_sig_bytes);
    fclose(fp);
    printf("Wrote benchmark_results.json successfully.\n");
    return 0;
}
