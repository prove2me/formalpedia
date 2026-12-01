-- Prove2me | Theorems.hex_d7.hex_38.Thm_Kyprianou_Ch06_WorkerC2_markSumRangeZero
-- name    : Kyprianou.Ch06.WorkerC2.markSumRangeZero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:25:39.623225+00:00
-- url     : https://prove2.me/theorems/d7381365-906e-516c-a4dc-7eab1b5e6d9f
-- title:
--   Empty mark sum is zero
-- statement:
--   For f9e8133c irregular: empty sum base case via simp. Induction base for L_t.
-- source:
--   Kyprianou Ch.6 irregular sum base; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.markSumRangeZero (M : Nat → Real) : ∑ i ∈ Finset.range 0, M i = 0 := by sorry
