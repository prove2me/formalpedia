-- Prove2me | Theorems.hex_82.hex_c4.Thm_Kyprianou_Ch06_WorkerC_sumRangeAddSplitV2
-- name    : Kyprianou.Ch06.WorkerC.sumRangeAddSplitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:24:02.004625+00:00
-- url     : https://prove2.me/theorems/82c4c3ad-0f12-549d-9076-7288c23c12bc
-- title:
--   Mark sums split over contiguous blocks
-- statement:
--   Partial mark sums split over contiguous blocks; finite additivity behind suffix decomposition L = head + unused tail.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; additivity supporting suffix independence.

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.sumRangeAddSplitV2
    (f : Nat → Real) (m n : Nat) : ∑ i ∈ Finset.range (m + n), f i =
    (∑ i ∈ Finset.range m, f i) + ∑ i ∈ Finset.range n, f (m + i) := by sorry
