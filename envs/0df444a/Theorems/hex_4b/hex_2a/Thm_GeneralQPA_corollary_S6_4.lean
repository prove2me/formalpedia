-- Prove2me | Theorems.hex_4b.hex_2a.Thm_GeneralQPA_corollary_S6_4
-- name    : GeneralQPA.corollary_S6_4
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:42.75002+00:00
-- url     : https://prove2.me/theorems/4b2a0099-63f0-50a1-9d1f-39be379d8d16
-- title:
--   Corollary S6.4 — exact sector-wise optimality of overhang removal under row-gap conditions (Eqs. (17)–(18))
-- statement:
--   Let $p$ be a sorted spectrum with $p_k$ nondegenerate, $[\varsigma]\vdash_d n$, $m\ge1$, $[\mu]$ the overhang removal environment and $[\lambda]\ne[\mu]$ a valid environment. For the all-site utility, ${}^kf_{[\mu],\mathrm{all}}>{}^kf_{[\lambda],\mathrm{all}}$ whenever
--
--   $$\Delta_{k-1,k}>2m^2\Big(m-1+\sum_{i=1}^{k-1}\frac{p_i}{D_{i,k}}\Big),\qquad\Delta_{k,k+1}>2m^2\Big(2m-1+\sum_{i=k+1}^{d}\frac{p_i}{D_{k,i}}\Big)$$
--
--   (the first condition omitted at $k=1$, the second at $k=d$); in particular whenever $\Delta_{k,\min}>2m^2(2m-1+1/D_{k,\min})$, with $\Delta_{k,\min}$ the minimum of the existing adjacent gaps. For the one-site utility, ${}^kf_{[\mu],\mathrm{one}}>{}^kf_{[\lambda],\mathrm{one}}$ whenever
--
--   $$\Delta_{k-1,k}>2\sum_{i=1}^{k-1}\frac{p_i}{D_{i,k}},\qquad\Delta_{k,k+1}>\max\Big(m,2\sum_{i=k+1}^d\frac{p_i}{D_{k,i}}\Big),$$
--
--   and in particular whenever $\Delta_{k,\min}>\max(m,2/D_{k,\min})$.
--
--   Differences from the source:
--   - reading: the nonasymptotic setting → p sorted (Definition 1) with p_k nondegenerate, other eigenvalues arbitrary; reason: Definition 1 and Section S5
--   - encoding: ∆_{k,min} (minimum of the existing adjacent gaps) and D_{k,min} → rowGapMin = min_{j∈J} ∆_{j,j+1} and DkMin = min_{j∈J} D_{j,j+1}; reason: the same minima for a sorted spectrum
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S6.4, p. 71 (PDF 87)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S6.4 (Sector-wise nonasymptotic optimality), PDF 87. Sorted spectrum, `p_k`
nondegenerate, `[ς] ⊢_d n`, `m ≥ 1`, `[µ]` the overhang removal rule and `[λ] ≠ [µ]` any valid
environment. All-site: `kf_all(µ) > kf_all(λ)` whenever
`∆_{k−1,k} > 2m²(m − 1 + Σ_{i<k} p_i/D_{i,k})` and `∆_{k,k+1} > 2m²(2m − 1 + Σ_{i>k} p_i/D_{k,i})`
(Eq. (S538); the first condition is omitted at `k = 1`, the second at `k = d`); in particular when
`∆_{k,min} > 2m²(2m − 1 + 1/D_{k,min})`. One-site: `kf_one(µ) > kf_one(λ)` whenever
`∆_{k−1,k} > 2 Σ_{i<k} p_i/D_{i,k}` and `∆_{k,k+1} > max(m, 2 Σ_{i>k} p_i/D_{k,i})` (Eq. (S539)); in
particular when `∆_{k,min} > max(m, 2/D_{k,min})`. -/
theorem corollary_S6_4 {d n : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (k : Fin d)
    (hk : IsNondegAt p k) (ς : YD d) (hς : IsPartitionOf n ς) (m : ℕ) (hm : 1 ≤ m)
    (lam : YD d) (hlam : IsValidEnv ς lam m) (hne : lam ≠ overhangRemoval ς k m) :
    let μ := overhangRemoval ς k m
    let Sa : ℝ := ∑ i ∈ Finset.univ.filter (· < k), p i / specGap p i k
    let Sb : ℝ := ∑ i ∈ Finset.univ.filter (k < ·), p i / specGap p k i
    ((∀ h : 0 < k.val, ((ς ⟨k.val - 1, by omega⟩ - ς k : ℤ) : ℝ) > 2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1 + Sa)) →
      (∀ h : k.val + 1 < d,
        ((ς k - ς (nextRow k h) : ℤ) : ℝ) > 2 * (m : ℝ) ^ 2 * (2 * (m : ℝ) - 1 + Sb)) →
      sectorUtilityAll ς lam m k p < sectorUtilityAll ς μ m k p) ∧
    ((rowGapMin ς k : ℝ) > 2 * (m : ℝ) ^ 2 * (2 * (m : ℝ) - 1 + 1 / DkMin p k) →
      sectorUtilityAll ς lam m k p < sectorUtilityAll ς μ m k p) ∧
    ((∀ h : 0 < k.val, ((ς ⟨k.val - 1, by omega⟩ - ς k : ℤ) : ℝ) > 2 * Sa) →
      (∀ h : k.val + 1 < d, ((ς k - ς (nextRow k h) : ℤ) : ℝ) > max (m : ℝ) (2 * Sb)) →
      sectorUtilityOne ς lam m k p < sectorUtilityOne ς μ m k p) ∧
    ((rowGapMin ς k : ℝ) > max (m : ℝ) (2 / DkMin p k) →
      sectorUtilityOne ς lam m k p < sectorUtilityOne ς μ m k p) := by sorry

end GeneralQPA
