-- Prove2me | Theorems.hex_65.hex_82.Thm_PvsNP_SplitWitnessWidth_diagonal_witnesses_force_cut_width
-- name    : PvsNP.SplitWitnessWidth.diagonal_witnesses_force_cut_width
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T11:15:55.287256+00:00
-- url     : https://prove2.me/theorems/65829b86-1b72-58fd-80e2-3694f2c61ca4
-- title:
--   Split auxiliary witnesses for diagonal nonzero entries force the full cut width
-- statement:
--   Over a field, consider an evaluation obtained by pairing a vector determined by a row index and a prefix with a vector determined by a column index and a suffix. At distinct row and column indices the evaluation vanishes for every prefix and suffix. At equal indices, some pair of auxiliary inputs has nonzero evaluation. Prove that the common vector dimension is at least the number of indices. The prefix and suffix may vary with the diagonal entry.
-- source:
--   Cut-rank argument in the style of Nisan, Lower bounds for non-commutative computation, STOC 1991, applied to simultaneous zero queries with auxiliary indices split at the cut.

import Mathlib

set_option autoImplicit false

theorem PvsNP.SplitWitnessWidth.diagonal_witnesses_force_cut_width {Index Prefix Suffix State K : Type}
    [Fintype Index] [Fintype State] [Field K]
    (left : Index → Prefix → State → K) (right : Index → Suffix → State → K)
    (offDiagonal : ∀ i j, i ≠ j → ∀ p q, ∑ s, left i p s * right j q s = 0)
    (onDiagonal : ∀ i, ∃ p q, ∑ s, left i p s * right i q s ≠ 0) :
    Fintype.card Index ≤ Fintype.card State := by
  sorry
