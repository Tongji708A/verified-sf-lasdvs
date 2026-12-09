# `[Preliminary Work]` `verified-sf-lasdvs`: Five-Theorem Cryptanalysis of `LaSDVS` (`arXiv:2504.16571v2`) and Trapdoor-Free Sequential-Ring Repair (`SF-LaSDVS`) in Lean 4.31.0 & C11

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


> [!NOTE]
> **Preliminary Work, Disclaimer & Original Authors' Rights Notice**
> - **Preliminary Work Status**: This repository and its companion manuscript (`paper/main.pdf`) constitute an **unrefereed preliminary working draft** (December 2026, not yet peer-reviewed), shared strictly `"AS IS"` without warranty of any kind for academic verification and discussion.
> - **Original Authors' Rights**: All intellectual property, credit, and rights for the external scheme analyzed in this study — **`LaSDVS`** (*"LaSDVS: A Post-Quantum Secure Compact Strong-Designated Verifier Signature"*, `arXiv:2504.16571v2`, by Swagatam Poddar, Dheerendra Mishra, Saraju P. Mohanty, Gautam Srivastava, and Sugata Gangopadhyay) — belong exclusively to its original authors. This repository provides an independent machine-checked Lean 4.31.0 formalization, reproducible C11 cryptanalysis benchmarks, and a repaired trapdoor-free construction (`SF-LaSDVS`).
> - **Author & Affiliation**: **Hao Xu** (`hxu@tongji.edu.cn`), College of Electronic and Information Engineering, Tongji University, Shanghai, China.

---

## 1. What Problems We Found in `LaSDVS` (`arXiv:2504.16571v2`) & How We Improved It (`SF-LaSDVS`)

`LaSDVS` operates over the Dilithium negacyclic ring $\mathcal{R}_q = \mathbb{Z}_q[X]/(X^{256}+1)$ ($q = 8{,}380{,}417$) and claims Strong Unforgeability (`Theorem 1`, `SU-CMA`), Non-Transferability (`Theorem 2`, `NT`), Privacy of Signer's Identity (`Theorem 3`, `PSI`), Non-Delegatability (`Theorem 4`, `ND`), and a headline $\mathcal{O}(\log q)$ signer secret key size (`Table 2`). Our line-by-line algebraic and formal audit uncovered **five polynomial-time breaks (`1,000 / 1,000` across `1,000` randomized C11 trials)** refuting all four security theorems and honest completeness:

| Failure ID | Target in `LaSDVS` (`arXiv:2504.16571v2`) | Root Mathematical / Algorithmic Defect | Empirical Break (`1,000` C11 Trials on AMD Ryzen TR 7960X) | Our Improvement in `SF-LaSDVS` |
| :--- | :--- | :--- | :--- | :--- |
| **`ATK-1`** | `SignKeyGen` (§4.2 lines 664–666), `Table 2` (`|sk_S| = O(log q)`), **`Theorem 1` (`SU-CMA`)** | Samples `28` integer scalars $\mathbf{s} \in \{-64,\dots,64\}^{28}$ while publishing $t(X) = \sum_{j=1}^{28} a_j(X) s_j \bmod q \in \mathcal{R}_q$ (`256` public $\mathbb{F}_q$-coefficients in `28` scalar unknowns) | **`1000 / 1000` (`100.0%`)** `0`-query $\mathbb{F}_q$ Gaussian elimination key recovery in **`0.0258 ms`** (`25.8 µs`) | Underdetermined rank-`(4, 9)` Module keys ($\mathbf{s}_S \in [-2,2]_{256}^9$, `2,304` secret coords in `1,024` $\mathbb{Z}_q$-eqs, `167.9`-bit Core-SVP, `32 B` seed) -> **`0 / 1000`** |
| **`ATK-2`** | `Verify` (line 686) & `Simul` (line 696) | Checks $\|\mathbf{z}\|_2 < \eta\sigma\sqrt{l+k} \approx 63.50$ (`12^2 * 28 = 4032 < 64^2 = 4096`), missing $\sqrt{n} = 16$ and $\|\mathbf{s} c_1\|_2 > 2\times 10^4$; `Simul` references unbound $\mathbf{z}$ and calls `RingSample` at $\sigma = 8 < 2\sqrt{nk}$ | **`0 / 1000` (`0.0%`)** verbatim honest signatures accepted by `Verify` | Trapdoor-free sequential ring + deterministic rank-`5` FO-MLWE envelope with **`204.6×`** zero-error margin ($10{,}242 \ll 2{,}095{,}104 = \lfloor q/4 \rfloor$) -> **`1000 / 1000` (`Sign` & `Simul`)** |
| **`ATK-3`** | Ring-patched `LaSDVS*` `Sign` (line 680) vs. `Simul` (line 694), **`Theorem 2` (`NT`)** | `Sign` outputs $\mathbf{z} = \mathbf{s}\cdot c_1 + \mathbf{y}$ **without rejection sampling** ($\|\mathbf{z}\|_2 > 20{,}000$), whereas `Simul` samples $\mathbf{z}' \leftarrow \mathcal{D}_\sigma^{28}$ ($\|\mathbf{z}'\|_2 \approx 677$) | **`1000 / 1000` (`100.0%`)** `1`-signature zero-key distinguisher ($\mathsf{Adv}^{\mathrm{NT}} = \mathbf{0.5000}$) | Symmetric rejection window $[-130{,}994, 130{,}994]$ ($B_{\mathrm{mask}} = 131{,}072$, shift $\le 78$) giving exact conditional uniformity $\Delta_{\mathrm{TV}}(\mathsf{Sign},\mathsf{Simul}) = 0$ -> **`Adv = 0.0140`** |
| **`ATK-4`** | Ring-patched `LaSDVS*` `Sign` (line 681), **`Theorem 3` (`PSI`)** | Sends $c_1$ **in the clear** inside $\mathsf{sig} = (\mathbf{c}_0, c_1, \mathbf{z})$; in the `PSI` game (§3.2 lines 598–611), $\mathcal{A}$ holding $(\mathbf{s}_0, \mathbf{s}_1)$ tests $\|\mathbf{z} - \mathbf{s}_0 c_1\|_2 < \|\mathbf{z} - \mathbf{s}_1 c_1\|_2$ | **`1000 / 1000` (`100.0%`)** `1`-signature signer identification without $sk_V$ ($\mathsf{Adv}^{\mathrm{PSI}} = \mathbf{0.5000}$) | Encrypts signer-branch digest $h_0$ inside rank-`5` FO-MLWE (`165.3`-bit Core-SVP) while $(\mathbf{z}_S, \mathbf{z}_V)$ are independent of $\mathbf{s}_b$ -> **`Adv = 0.0110`** |
| **`ATK-5`** | `VerKeyGen` (line 673), `Verify` (line 687), `Simul` (line 696), **`Theorem 4` (`ND`, line 1021)** | Splits $sk_V = (\mathbf{R}_{\mathbf{b}_0}, \mathbf{R}_{\mathbf{b}_1})$: `Verify` uses only $\mathbf{R}_{\mathbf{b}_0}$ and `Simul` uses only $\mathbf{R}_{\mathbf{b}_1}$; delegating $W = \mathbf{R}_{\mathbf{b}_1}$ alone gives `100%` valid simulation while $\mathbf{R}_{\mathbf{b}_0}$ is information-theoretically unrecoverable | **`1000 / 1000` (`100.0%`)** partial-key delegation without $\mathbf{R}_{\mathbf{b}_0}$ extraction | Unified `32 B`-seeded $\mathbf{s}_V$ shared by both `Verify` (KEM decapsulation) and `Simul` ($\mathbf{t}_V = \mathbf{A}\mathbf{s}_V$ ring branch), enabling $H_1$-forking MSIS extraction -> **`0 / 1000`** |

### Footprint & Speed Summary (AMD Ryzen Threadripper 7960X, Clang 22 `-O3 -std=c11`)

- **Verifier Secret Key $|sk_V|$**: **`32 B`** seed vs. `176,640 B` dual gadget trapdoors (**`5,520×` smaller**).
- **Verifier Public Key $|pk_V|$**: **`6,624 B`** (`9` packed $\mathcal{R}_q$ polynomials) vs. `41,216 B` (`56` $\mathcal{R}_q$ polynomials, **`6.22×` smaller**).
- **Wire Signature $|\sigma|$**: **`14,848 B` (`14.50 KiB`)** vs. `43,776 B` (`42.75 KiB`, **`2.95×` smaller / `-66.08%`**).
- **Sub-0.5 ms Verification**: `Sign` **`1.526 ms`**, `Simul` **`1.605 ms`**, `Verify` **`0.485 ms`**.

---

## 2. What We Accomplished (`28` Machine-Checked Lean 4.31.0 Theorems, Zero `sorry`)

All `28` public theorems across four modules compile cleanly under Lean `v4.31.0` + Mathlib `v4.31.0` with `-DwarningAsError=true` and pass `#print axioms` audit in `VerifiedSFLaSDVS/Audit/Axioms.lean` (`0 sorryAx`, `0` custom axioms):

| Module | Lean Theorem Identifier | Formalized Statement |
| :--- | :--- | :--- |
| `ScalarPublicKeyAndNormFalsification` | `lasdvs_prime_modulus_and_ntt_congruence` | $q = 2^{23} - 2^{13} + 1 = 8{,}380{,}417$, $512 \mid (q - 1)$, and $1753^{256} \equiv -1 \pmod q$ |
| `ScalarPublicKeyAndNormFalsification` | `lasdvs_scalar_key_overdetermined_dimension` | $28 < 256$ (`228` redundant $\mathbb{F}_q$ checks) and $129^{28} < q^{28} < q^{256}$ |
| `ScalarPublicKeyAndNormFalsification` | `lasdvs_zero_query_pk_unique_scalar_recovery` | Left-invertible $28 \times 28$ public submatrix $\mathbf{M}$ uniquely recovers $\mathbf{s} = \mathbf{M}^{-1}\mathbf{t}$ (`0` queries) |
| `ScalarPublicKeyAndNormFalsification` | `lasdvs_verbatim_verify_bound_squared_ceiling` | $(12)^2 \cdot 28 = 4032 < 64^2 = 4096$ (`Verify` squared ceiling below one boundary integer) |
| `ScalarPublicKeyAndNormFalsification` | `lasdvs_honest_response_exceeds_verbatim_bound` | $|z_0| \ge 64 \land \mathrm{rest\_sq} \ge 0 \implies 4032 < z_0^2 + \mathrm{rest\_sq}$ (`100%` honest rejection) |
| `ScalarPublicKeyAndNormFalsification` | `lasdvs_mp12_smoothing_parameter_deficit` | $\sigma^2 = 64 < 4 \cdot 256 \cdot 23 = 23{,}552$ (MP12 gadget smoothing deficit) |
| `ScalarPublicKeyAndNormFalsification` | `lasdvs_sf_module_sis_underdetermined_rank` | Rank-`(4, 9)` Module system has `1,024 < 2,304` (`1,280`-dim $\mathbb{F}_q$-kernel) |
| `NonTransferabilityAndAnonymityFalsification` | `lasdvs_unmasked_sign_algebraic_shift` | $(sc + y) - y = sc$ in `Sign` vs. $y' - y' = 0$ in `Simul` |
| `NonTransferabilityAndAnonymityFalsification` | `lasdvs_sign_vs_simul_norm_separation` | Reverse-triangle separation $|z'| \le B_y < |sc + y|$ whenever $2 B_y < |sc|$ |
| `NonTransferabilityAndAnonymityFalsification` | `lasdvs_zero_key_nt_distinguisher_exact` | Zero-key threshold `decide (B_y < |z|)` separates `Sign` (`true`) from `Simul` (`false`) |
| `NonTransferabilityAndAnonymityFalsification` | `lasdvs_psi_residual_cancels_true_signer` | Candidate shift subtraction cancels $sc_b$ iff candidate matches true signer $b$ |
| `NonTransferabilityAndAnonymityFalsification` | `lasdvs_psi_exact_signer_identification` | $|(sc_b + y) - sc_b| < |(sc_b + y) - sc_{1-b}|$ whenever $2 B_y < |sc_0 - sc_1|$ |
| `NonTransferabilityAndAnonymityFalsification` | `sf_rejection_window_uniform_bijection` | Unique preimage $y = z - \delta \in [-131{,}072, 131{,}072]$ for all $|z| \le 130{,}994, |\delta| \le 78$ |
| `NonTransferabilityAndAnonymityFalsification` | `sf_mask_and_rejection_rate_bounds` | $2 \cdot 130{,}994 + 1 = 261{,}989 < 2^{18}$ (`18`-bit packing) and $(261989/262145)^9 > 0.99$ |
| `SplitTrapdoorDelegationFalsification` | `lasdvs_split_trapdoor_functional_decoupling` | `Simul` output is invariant under arbitrary replacement $\mathbf{R}_{\mathbf{b}_0} \mapsto \mathbf{R}_{\mathbf{b}_0}'$ |
| `SplitTrapdoorDelegationFalsification` | `lasdvs_partial_key_delegation_accepts_universally` | Delegated $W = \mathbf{R}_{\mathbf{b}_1}$ passes `Verify(R_{b_0}, ·)` with probability `1` |
| `SplitTrapdoorDelegationFalsification` | `lasdvs_no_extractor_recovers_independent_Rb0` | No extractor $\mathcal{E}(\mathbf{R}_{\mathbf{b}_1})$ can recover $\mathbf{R}_{\mathbf{b}_0}$ across $\mathbf{R}_{\mathbf{b}_0} \ne \mathbf{R}_{\mathbf{b}_0}'$ |
| `SplitTrapdoorDelegationFalsification` | `lasdvs_nd_proof_line1021_lwe_circularity` | Ciphertext $\mathbf{c}_0 = \mathbf{b}_0 s + \mathbf{e}_0$ has zero algebraic dependence on $(\mathbf{b}_1, \mathbf{R}_{\mathbf{b}_1})$ |
| `SplitTrapdoorDelegationFalsification` | `sf_unified_key_couples_verify_and_simul` | Unified $\mathbf{s}_V$ couples KEM decapsulation and ring commitment $\mathbf{A}\mathbf{z}_V - c_V \mathbf{t}_V = \mathbf{A}\mathbf{y}_V$ |
| `SplitTrapdoorDelegationFalsification` | `sf_aos_forking_extracts_unified_verifier_key` | $H_1$-forking yields $\mathbf{A}(\Delta\mathbf{z}_V - \Delta c_V \mathbf{s}_V) = \mathbf{0}$ with $\|\Delta\mathbf{z}_V\|_\infty \le 261{,}988$ |
| `SplitTrapdoorDelegationFalsification` | `sf_short_msis_uniqueness_recovers_exact_sV` | Short-kernel MSIS injectivity ($262{,}144 < (q-1)/2$) pins $\Delta\mathbf{z}_V = \Delta c_V \mathbf{s}_V$ |
| `SFLaSDVSZeroErrorEnvelopeAndSoundness` | `sf_mlwe_envelope_worst_case_noise_bound` | Rank-`5` decryption noise $|e_{\mathrm{tot}}|_\infty \le 10{,}242$ with $204 \cdot 10{,}242 < \lfloor q/4 \rfloor = 2{,}095{,}104$ |
| `SFLaSDVSZeroErrorEnvelopeAndSoundness` | `sf_zero_error_bit_decoding_exact` | Threshold $|b \cdot 4{,}190{,}208 + e| > 2{,}095{,}104$ decodes $b \in \{0,1\}$ with `0` error for $|e| \le 10{,}242$ |
| `SFLaSDVSZeroErrorEnvelopeAndSoundness` | `sf_aos_sequential_ring_completeness_both_branches` | Both `Sign` and `Simul` satisfy $\mathbf{A}\mathbf{z}_S - c_S\mathbf{t}_S = \mathbf{w}_0$ and $\mathbf{A}\mathbf{z}_V - c_V\mathbf{t}_V = \mathbf{w}_1$ |
| `SFLaSDVSZeroErrorEnvelopeAndSoundness` | `sf_aos_sign_simul_symmetric_bijection` | Exact symmetric mask bijection on both branches ($\Delta_{\mathrm{TV}}(\mathsf{Sign},\mathsf{Simul}) = 0$) |
| `SFLaSDVSZeroErrorEnvelopeAndSoundness` | `sf_psi_unconditional_signer_anonymity` | Every accepted $z_S \in [-130{,}994, 130{,}994]$ is valid under both candidate shifts $cs_0, cs_1 \in [-78, 78]$ |
| `SFLaSDVSZeroErrorEnvelopeAndSoundness` | `sf_fo_reencryption_blocks_ciphertext_malleability` | Deterministic FO re-encryption pins $(ct', \mathrm{mask}', \mathrm{tag}')$ uniquely (`SU-CMA`) |
| `SFLaSDVSZeroErrorEnvelopeAndSoundness` | `sf_wire_and_key_footprint_strictly_beats_lasdvs` | Machine-checked `5,520×` $|sk_V|$, `6.22×` $|pk_V|$, and `-66.08%` $|\sigma|$ reductions |

---

## 3. Open Problems Encountered During Verification & Our Solutions

1. **Open Problem 1 — Avoiding Under-Parameterized Repair (`k = 2` MSIS & Single-Polynomial RLWE KEM at $q = 8{,}380{,}417$)**:
   - *Challenge*: During formalization of Module 1 (`lasdvs_sf_module_sis_underdetermined_rank`), an initial compact draft with $k_{\mathrm{ring}} = 2$ (`512` $\mathbb{Z}_q$-equations) and a single-polynomial RLWE KEM at $n = 256, q = 8{,}380{,}417$ was audited via primal/dual BKZ Core-SVP estimation and found to yield only `89.4` Core-SVP bits on MSIS and `< 60` bits on `1`-poly RLWE.
   - *Our Solution*: We lifted the ring module to $(k_{\mathrm{ring}}, \ell) = (4, 9)$ (`1,024` $\mathbb{Z}_q$-equations, `2,304` coordinates in $[-2, 2]$) and upgraded the FO challenge envelope to rank-$5$ Module-LWE ($\mathbf{B}_{\mathrm{kem}} \in \mathcal{R}_q^{5 \times 5}$, sharing $\mathbf{s}_{V,0..4}$ with $\mathbf{t}_V$). This achieves **`167.9` Core-SVP bits** on $pk_S$, **`165.3` Core-SVP bits** on combined $(t_V, p_V)$ and KEM ciphertexts, and **`245.0` Core-SVP bits** on MSIS while keeping worst-case decryption noise at $10{,}242 \ll 2{,}095{,}104$ (`204.6×` deterministic zero-error margin) and wire size at `14.50 KiB` (`66.1%` smaller than `LaSDVS`).
2. **Open Problem 2 — Fast Kernel Evaluation of $256$-th Power NTT Roots in Lean 4.31.0**:
   - *Challenge*: Evaluating `(1753 ^ 256) % 8380417` directly via `decide` constructs an unreduced `2,816`-bit natural number inside Lean's kernel.
   - *Our Solution*: We factored $1753^{256} \bmod q$ into four nested fourth-power modular steps (`z4 → z16 → z64 → z64^4 % q`) and proved exponential keyspace inequalities via `Nat.pow_lt_pow_left` / `Nat.pow_lt_pow_right`, cutting cold-verification time to `< 3 seconds`.

---

## 4. Repository Layout & Reproducibility

- `VerifiedSFLaSDVS/` — 4 Lean 4.31.0 proof modules (`28` zero-`sorry` theorems) + `Audit/Axioms.lean`.
- `experiments/` — Standalone C11 benchmark suite (`sf_lasdvs_math.h`, `sf_lasdvs_eval.c`, `build_c11.bat`, `benchmark_results.json`, `generate_figures.py`).
- `paper/` — Preliminary working paper (`main.pdf`, `main.tex`, `refs.bib`, `figures/fig_sf_lasdvs_eval.pdf`).

```bash
lake build
lake env lean VerifiedSFLaSDVS/Audit/Axioms.lean
```
