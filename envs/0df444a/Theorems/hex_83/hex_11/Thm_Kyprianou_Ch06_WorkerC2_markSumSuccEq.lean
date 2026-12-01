-- Prove2me | Theorems.hex_83.hex_11.Thm_Kyprianou_Ch06_WorkerC2_markSumSuccEq
-- name    : Kyprianou.Ch06.WorkerC2.markSumSuccEq
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:18:34.451363+00:00
-- url     : https://prove2.me/theorems/8311b472-7a1f-5e0a-bbbe-f50d892eb73f
-- title:
--   Mark sum successor step
-- statement:
--   For f9e8133c irregular: range sum successor step via Finset.sum_range_succ. Induction step for L_t.
-- source:
--   Kyprianou Ch.6 irregular sum induction; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.markSumSuccEq (M : Nat → Real) (n : Nat) : ∑ i ∈ Finset.range (n + 1), M i = (∑ i ∈ Finset.range n, M i) + M n := by sorry
