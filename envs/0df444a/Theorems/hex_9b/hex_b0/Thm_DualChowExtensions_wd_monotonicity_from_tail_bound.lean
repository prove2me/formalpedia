-- Prove2me | Theorems.hex_9b.hex_b0.Thm_DualChowExtensions_wd_monotonicity_from_tail_bound
-- name    : DualChowExtensions.wd_monotonicity_from_tail_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:09:44.700392+00:00
-- url     : https://prove2.me/theorems/9bb0a995-8635-533b-b427-fb8b91e8644c
-- title:
--   Wd monotonicity from tail bound: **Theorem 5A (Unconditional All-Rank, All-j W/D Monotonicity from Exact Tail Bound):**
-- statement:
--   **Theorem 5A (Unconditional All-Rank, All-j W/D Monotonicity from Exact Tail Bound):**
--       Using the true complementary binomial tail ratio `ψ_i(m) = C(m-1-i, r-2-i) / C(m, r-1)`,
--       whenever `0 ≤ T ≤ T_upper` (where `T = ∑_{i=j+2}^{r-2} (Ψ_i - ψ_i) ≤ ∑_{i=j+2}^{r-2} Ψ_i = T_upper`)
--       and `Ψ_{j+1}^2 ≥ (Ψ_j - Ψ_{j+1}) * T_upper`, we have `w_j * d_{j+1} ≤ w_{j+1} * d_j`
--       unconditionally for every rank `r ≥ 2` and every `0 ≤ j ≤ r - 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DualChowExtensions.wd_monotonicity_from_tail_bound` from `lean/DualChowExtensionsSharp.lean` (`ARR-2026-4QBJPPCHQF915APP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Dual Chow Polynomials Beyond Paving Matroids: Universal Truncation-Augmentation Equivalence, All-Rank Nullity-<=3 Paving-Plus-Coloop Interlacing, Sharp Rank-4 &", AIRR.SCIENCE record ARR-2026-4QBJPPCHQF915APP, https://airr.science/papers/ARR-2026-4QBJPPCHQF915APP/ (DOI: 10.5281/zenodo.24731803) — lean/DualChowExtensionsSharp.lean#L606-L648

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem DualChowExtensions.wd_monotonicity_from_tail_bound
    (Ψ ψ : Nat → Int) (j tailLen : Nat) (T_upper : Int)
    (hΨ_nn : 0 ≤ Ψ (j + 1))
    (hψ_j_nn : 0 ≤ ψ j)
    (hψ_dec : ψ (j + 1) ≤ ψ j)
    (hΨ_dec : Ψ (j + 1) ≤ Ψ j)
    (hΨ_ge_ψ_jp : ψ (j + 1) ≤ Ψ (j + 1))
    (hP_nn : ∀ k, k < j → 0 ≤ ψ k)
    (hT_nn : 0 ≤ sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen)
    (hT_le : sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen ≤ T_upper)
    (hQuad : (Ψ j - Ψ (j + 1)) * T_upper ≤ Ψ (j + 1) * Ψ (j + 1)) :
    let Pj := sumPrefix ψ j
    let T := sumRange (fun i => Ψ i - ψ i) (j + 2) tailLen
    let wj := Ψ j + Pj
    let wjp := Ψ (j + 1) + Pj + ψ j
    let dj := Ψ j + (Ψ (j + 1) - ψ (j + 1)) + T
    let djp := Ψ (j + 1) + T
    wj * djp ≤ wjp * dj := by sorry
