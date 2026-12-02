-- Prove2me | Theorems.hex_cc.hex_b0.Thm_EmulationAssociativeRecall_robust_local_field_iff
-- name    : EmulationAssociativeRecall.robust_local_field_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T13:45:24.632884+00:00
-- url     : https://prove2.me/theorems/ccb0d795-74b3-534b-8200-c503c5c3b160
-- title:
--   Exact positive-field margin for uncertain weights and a corrupted memory cue
-- statement:
--   For one target-aligned row with nominal weights $w_j$, nonnegative uncertainties $E_j$, and bias $b$, require a positive field for every set $S$ of at most $r$ sign errors and all $|v_j-w_j|\le E_j$. This is equivalent to $2\sum_{j\in S}w_j+\sum_j E_j < b+\sum_jw_j$ for every such $S$. The intervals are independent across coordinates. Equality permits a zero field.
-- source:
--   Original robust-margin exercise for the threshold local field of J. J. Hopfield, PNAS 79 (1982), pp. 2554–2556, https://doi.org/10.1073/pnas.79.8.2554 .

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace EmulationAssociativeRecall
theorem robust_local_field_iff (n r : Nat) (bias : ℝ) (weight error : Fin n → ℝ)
    (herr : ∀ j, 0 ≤ error j) :
    (∀ (bad : Finset (Fin n)) (actual : Fin n → ℝ), bad.card ≤ r →
      (∀ j, |actual j - weight j| ≤ error j) →
      0 < bias + ∑ j, if j ∈ bad then -(actual j) else actual j) ↔
    (∀ bad : Finset (Fin n), bad.card ≤ r →
      2 * (∑ j ∈ bad, weight j) + (∑ j, error j) < bias + ∑ j, weight j) := by sorry
end EmulationAssociativeRecall
