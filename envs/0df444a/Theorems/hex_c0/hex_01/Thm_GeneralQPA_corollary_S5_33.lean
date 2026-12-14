-- Prove2me | Theorems.hex_c0.hex_01.Thm_GeneralQPA_corollary_S5_33
-- name    : GeneralQPA.corollary_S5_33
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:25.47207+00:00
-- url     : https://prove2.me/theorems/c001f246-406d-5c0a-8dbb-b7d982c2cf46
-- title:
--   Corollary S5.33 — linearized sector-wise all-site lower bound and off-target upper bounds
-- statement:
--   Let $p$ be a sorted spectrum with $p_k$ nondegenerate and $[\varsigma]\vdash_d n$. For $1\le m\le\Delta_{k,k+1}$ ($\Delta_{d,d+1}=\infty$),
--
--   $$ {}^kf^{[\varsigma][m]}_{[\varsigma-me_k],\mathrm{all}}\ge1-\frac{m}{\tilde\Delta_{k-1,k}+m}\sum_{i=1}^{k-1}\frac{p_i}{D_{i,k}}-\frac m{\Delta_{k,k+1}}\sum_{i=k+1}^d\frac{p_i}{D_{k,i}},\qquad\tilde\Delta_{k-1,k}=\Delta_{k-1,k}+1.$$
--
--   For $m=1$ and an off-target row $\ell\ne k$ with $[\varsigma-e_\ell]$ valid,
--
--   $$ {}^kf^{[\varsigma][1]}_{[\varsigma-e_\ell],\mathrm{all}}\le\frac1{\Delta_{\ell,k}}\sum_{i=1}^{k-1}\frac{p_i}{D_{i,k}}\ (\ell<k),\qquad\le\frac1{\Delta_{k,\ell}+2}\Big(1+\sum_{i=k+1}^d\frac{p_i}{D_{k,i}}\Big)\ (\ell>k).$$
--
--   The first bound is the sector-wise input of the goal theorem S5.37.
--
--   Differences from the source:
--   - reading: the nonasymptotic setting → p sorted (Definition 1) with p_k nondegenerate, other eigenvalues arbitrary; reason: Definition 1 and Section S5
--   - reading: 'any off-target contribution ℓ ≠ k' → ℓ ≠ k with [ς − e_ℓ] a valid diagram; reason: only valid environments contribute
--   - encoding: terms with an empty sum at k = 1 or k = d → if-then-else terms equal to 0 there; reason: empty sums are 0 (Section S1 A c)
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S5.33, p. 63 (PDF 79)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S5.33, PDF 79. For `1 ≤ m ≤ ∆_{k,k+1}` (`∆_{d,d+1} = ∞`):
`kf^{[ς] [m]}_{[ς − m e_k], all} ≥ 1 − (m/(∆̃_{k−1,k} + m)) Σ_{i<k} p_i/D_{i,k} − (m/∆_{k,k+1}) Σ_{i>k} p_i/D_{k,i}`
(Eq. (S475), `∆̃_{k−1,k} = ∆_{k−1,k} + 1`; empty sums are `0`). For `m = 1` and an off-target row
`ℓ ≠ k`: `kf^{[ς] [1]}_{[ς − e_ℓ], all} ≤ (1/∆_{ℓ,k}) Σ_{i<k} p_i/D_{i,k}` (`ℓ < k`) and
`≤ (1/(∆_{k,ℓ} + 2))(1 + Σ_{i>k} p_i/D_{k,i})` (`ℓ > k`) (Eq. (S476)). -/
theorem corollary_S5_33 {d n : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (k : Fin d)
    (hk : IsNondegAt p k) (ς : YD d) (hς : IsPartitionOf n ς) :
    let Sa : ℝ := ∑ i ∈ Finset.univ.filter (· < k), p i / specGap p i k
    let Sb : ℝ := ∑ i ∈ Finset.univ.filter (k < ·), p i / specGap p k i
    (∀ m : ℕ, 1 ≤ m → (∀ h : k.val + 1 < d, (m : ℤ) ≤ ς k - ς (nextRow k h)) →
      1 - (if h : 0 < k.val then
            (m : ℝ) / ((shiftedGap ς ⟨k.val - 1, by omega⟩ k : ℝ) + m) * Sa else 0) -
          (if h : k.val + 1 < d then (m : ℝ) / ((ς k - ς (nextRow k h) : ℤ) : ℝ) * Sb else 0) ≤
        sectorUtilityAll ς (fun i => ς i - (m : ℤ) * unitVec k i) m k p) ∧
    (∀ ℓ : Fin d, ℓ ≠ k → RemovableAt ς ℓ →
      (ℓ < k → sectorUtilityAll ς (ς - unitVec ℓ) 1 k p ≤ (1 / (gap ς ℓ k : ℝ)) * Sa) ∧
      (k < ℓ → sectorUtilityAll ς (ς - unitVec ℓ) 1 k p ≤
        (1 / ((gap ς k ℓ : ℝ) + 2)) * (1 + Sb))) := by sorry

end GeneralQPA
