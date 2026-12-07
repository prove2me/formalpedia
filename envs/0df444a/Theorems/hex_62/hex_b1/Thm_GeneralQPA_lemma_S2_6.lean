-- Prove2me | Theorems.hex_62.hex_b1.Thm_GeneralQPA_lemma_S2_6
-- name    : GeneralQPA.lemma_S2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:18.056827+00:00
-- url     : https://prove2.me/theorems/62b13e08-2919-56a6-a7f6-e745fdbd5384
-- title:
--   Lemma S2.6 — union bound for the two gaps adjacent to row $k$
-- statement:
--   Let $p$ be a sorted spectrum and $[\varsigma]\sim\mathrm{SW}(p,n)$. For $1<k<d$ and $\alpha\ge0$,
--
--   $$\Pr\big(|\bar\Delta_{k-1,k}-D_{k-1,k}|\ge\alpha\ \vee\ |\bar\Delta_{k,k+1}-D_{k,k+1}|\ge\alpha\big)\le 4e^{-(\sqrt n\,\alpha-4)^2/32},$$
--
--   where $\bar\Delta_{i,j}=(\varsigma_i-\varsigma_j)/n$ and $D_{i,j}=p_i-p_j$. This is the two-gap event used for an interior target row.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit → every n; reason: no instance changes for n ≥ 1
--   - encoding: rows, symbols and spectral indices 1, …, d → Fin d, 0-based (Lean i is the paper's i + 1); reason: a relabelling; index differences such as (j − i) are unchanged
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Lemma S2.6, p. 10 (PDF 26)

import Mathlib
import Definitions.hex_a6.hex_93.Def_GeneralQPA_Tableaux

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Lemma S2.6 (Upper bound on probability of two row-difference deviations), PDF 26–27. For a
sorted spectrum `p`, `1 < k < d` and `α ≥ 0`, Eq. (S50). -/
theorem lemma_S2_6 {d : ℕ} (p : Fin d → ℝ) (hp : IsSortedSpectrum p) (n : ℕ) (α : ℝ)
    (hα : 0 ≤ α) (k : Fin d) (hk0 : 0 < k.val) (hk : k.val + 1 < d) :
    swPr p n (fun ς =>
        α ≤ |((ς ⟨k.val - 1, by omega⟩ - ς k : ℤ) : ℝ) / n - specGap p ⟨k.val - 1, by omega⟩ k| ∨
        α ≤ |((ς k - ς (nextRow k hk) : ℤ) : ℝ) / n - specGap p k (nextRow k hk)|) ≤
      4 * Real.exp (-(Real.sqrt n * α - 4) ^ 2 / 32) := by sorry

end GeneralQPA
