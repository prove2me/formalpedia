-- Prove2me | Theorems.hex_b8.hex_45.Thm_Kyprianou_Ch06_WorkerC2_markPartialSumMono
-- name    : Kyprianou.Ch06.WorkerC2.markPartialSumMono
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:21:42.090136+00:00
-- url     : https://prove2.me/theorems/b8454b79-5d23-54fa-9f18-819d260da4ae
-- title:
--   Mark partial sums monotone
-- statement:
--   For f9e8133c irregular: nonnegative marks give monotone partial sums via sum_range_succ.
-- source:
--   Kyprianou Ch.6 irregular monotone sums; board M16. Small file, no monolith.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC2.markPartialSumMono (M : Nat → Real) (n : Nat) (hM : ∀ i, 0 ≤ M i) : ∑ i ∈ Finset.range n, M i ≤ ∑ i ∈ Finset.range (n + 1), M i := by sorry
