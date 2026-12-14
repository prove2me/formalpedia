-- Prove2me | Theorems.hex_7b.hex_b2.Thm_GeneralQPA_theorem_S5_32
-- name    : GeneralQPA.theorem_S5_32
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:33.560599+00:00
-- url     : https://prove2.me/theorems/7bb23ba3-0429-5482-a783-f2d5b438339b
-- title:
--   Theorem S5.32 — nonasymptotic sector-wise all-site bounds for overhang and off-target removals
-- statement:
--   Let $p$ be a sorted spectrum with $p_k$ nondegenerate, $[\varsigma]\vdash_d n$, $C_{<k}=\sum_{i<k}\frac{p_i}{p_i-p_k}$ and $C_{\ge k}=\sum_{i>k}\frac{p_i}{p_k-p_i}$ (Eq. (S442) written in the original indices). For the overhang removal $[\mu]=[\varsigma-me_k]$ with $1\le m\le\Delta_{k,k+1}$, as long as the brackets are nonnegative,
--
--   $$ {}^kf^{[\varsigma][m]}_{[\mu],\mathrm{all}}\ge\frac{(\Delta_{k-1,k}+2-C_{<k})^{\overline m}}{(\Delta_{k-1,k}+2)^{\overline m}}\cdot\frac{(\Delta_{k,k+1}-C_{\ge k})^{\underline m}}{\Delta_{k,k+1}^{\underline m}},$$
--
--   where the first factor is omitted at $k=1$ and the second at $k=d$. For any off-target removal vector $\mathbf m$ ($0\le m_i\le\Delta_{i,i+1}$, $m=\sum_im_i$, $m_k<m$) and $[\lambda]=[\varsigma-\mathbf m]$,
--
--   $$ {}^kf^{[\varsigma][m]}_{[\lambda],\mathrm{all}}\le\Big(\frac{m\,m_{<k}(m_{<k}-1+C_{<k})}{\Delta_{k-1,k}}\Big)^{m_{<k}}\Big(\frac{m\,m_{>k}(2m_{>k}-1+C_{\ge k})}{\Delta_{k,k+1}+m_{>k}+1}\Big)^{m_{>k}},$$
--
--   with $m_{<k}=\sum_{i<k}m_i$ and $m_{>k}=\sum_{i>k}m_i$.
--
--   Differences from the source:
--   - encoding: the reindexed spectrum q of Eq. (S56) → the original p with target k: q_i = p_i (i < k), q_i = p_{i+1} (k ≤ i < d), q_d = p_k substituted; reason: the paper's own substitution at the end of the proofs of Corollary S5.33 and Theorem S5.37
--   - reading: the nonasymptotic setting → p sorted (Definition 1) with p_k nondegenerate, other eigenvalues arbitrary; reason: Definition 1 and Section S5
--   - reading: 'as long as the expressions in the brackets are nonnegative' → hypotheses ∆_{k−1,k} + 2 − C_{<k} ≥ 0 (k > 1) and ∆_{k,k+1} − C_{≥k} ≥ 0 (k < d); reason: a condition of the statement
--   - encoding: the off-target bound with ∆_{k−1,k} = 0 and m_{<k} > 0 (right side +∞) → hypothesis ∆_{k−1,k} > 0 whenever m_{<k} > 0; reason: excludes only the case where the printed bound is undefined (division by 0)
--   - encoding: factors omitted at k = 1 and k = d → if-then-else factors equal to 1 there; gaps of nonexistent rows set to 0 and never used; reason: the paper's convention
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Theorem S5.32, p. 60 (PDF 76)

import Mathlib
import Definitions.hex_30.hex_13.Def_GeneralQPA_Channels

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Theorem S5.32 (Nonasymptotic bounds on optimal sector-wise utility), PDF 76. Sorted spectrum,
`p_k` nondegenerate, `[ς] ⊢_d n`, `C_{<k} = Σ_{i<k} p_i/(p_i − p_k)`, `C_{≥k} = Σ_{i>k} p_i/(p_k − p_i)`
(Eq. (S442) after the reindexing (S56)). For the overhang removal `[µ] = [ς − m e_k]`
(`m ≤ ∆_{k,k+1}`), as long as the brackets are nonnegative,
`kf ≥ (∆_{k−1,k} + 2 − C_{<k})^{\overline{m}}/(∆_{k−1,k} + 2)^{\overline{m}} · (∆_{k,k+1} − C_{≥k})^{\underline{m}}/∆_{k,k+1}^{\underline{m}}`
(Eq. (S444); the first factor is omitted at `k = 1`, the second at `k = d`). For any off-target
removal vector (`0 ≤ m_i ≤ ∆_{i,i+1}`, `m_k < m`), `[λ] = [ς − m]`,
`kf ≤ (m m_{<k}(m_{<k} − 1 + C_{<k})/∆_{k−1,k})^{m_{<k}} (m m_{>k}(2m_{>k} − 1 + C_{≥k})/(∆_{k,k+1} + m_{>k} + 1))^{m_{>k}}`
(Eq. (S446)). -/
theorem theorem_S5_32 {d n : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (k : Fin d)
    (hk : IsNondegAt p k) (ς : YD d) (hς : IsPartitionOf n ς) :
    let Clt : ℝ := ∑ i ∈ Finset.univ.filter (· < k), p i / (p i - p k)
    let Cge : ℝ := ∑ i ∈ Finset.univ.filter (k < ·), p i / (p k - p i)
    let gapAbove : ℝ := if h : 0 < k.val then ((ς ⟨k.val - 1, by omega⟩ - ς k : ℤ) : ℝ) else 0
    let gapBelow : ℝ := if h : k.val + 1 < d then ((ς k - ς (nextRow k h) : ℤ) : ℝ) else 0
    (∀ m : ℕ, 1 ≤ m → (k.val + 1 < d → (m : ℝ) ≤ gapBelow) →
      (0 < k.val → 0 ≤ gapAbove + 2 - Clt) → (k.val + 1 < d → 0 ≤ gapBelow - Cge) →
      (if 0 < k.val then rising (gapAbove + 2 - Clt) m / rising (gapAbove + 2) m else 1) *
          (if k.val + 1 < d then falling (gapBelow - Cge) m / falling gapBelow m else 1) ≤
        sectorUtilityAll ς (fun i => ς i - (m : ℤ) * unitVec k i) m k p) ∧
    (∀ mv : Fin d → ℕ, (∀ (i : Fin d) (h : i.val + 1 < d), (mv i : ℤ) ≤ ς i - ς (nextRow i h)) →
      mv k < ∑ i, mv i →
      (0 < ∑ i ∈ Finset.univ.filter (· < k), mv i → 0 < gapAbove) →
      let mm : ℝ := ∑ i, mv i
      let mlt : ℕ := ∑ i ∈ Finset.univ.filter (· < k), mv i
      let mgt : ℕ := ∑ i ∈ Finset.univ.filter (k < ·), mv i
      sectorUtilityAll ς (fun i => ς i - mv i) (∑ i, mv i) k p ≤
        (mm * mlt * ((mlt : ℝ) - 1 + Clt) / gapAbove) ^ mlt *
          (mm * mgt * (2 * (mgt : ℝ) - 1 + Cge) / (gapBelow + mgt + 1)) ^ mgt) := by sorry

end GeneralQPA
