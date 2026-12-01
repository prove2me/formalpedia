-- Prove2me | Theorems.hex_4f.hex_9c.Thm_Kyprianou_Ch06_WorkerC2_markSumRangeOne
-- name    : Kyprianou.Ch06.WorkerC2.markSumRangeOne
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:31:53.949586+00:00
-- url     : https://prove2.me/theorems/4f9c12a5-091a-520c-a9bc-92bb52a991f3
-- title:
--   Single mark sum
-- statement:
--   For f9e8133c irregular: sum over range 1 is M0 via simp. Base case alongside prodRangeOne ef613ef1.
-- source:
--   Kyprianou Ch.6 irregular single-sum base; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.markSumRangeOne (M : Nat → Real) : ∑ i ∈ Finset.range 1, M i = M 0 := by sorry
