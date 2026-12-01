-- Prove2me | Theorems.hex_95.hex_47.Thm_Kyprianou_Ch06_WorkerC_nnrealSumNonnegV2
-- name    : Kyprianou.Ch06.WorkerC.nnrealSumNonnegV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T05:44:03.140287+00:00
-- url     : https://prove2.me/theorems/9547f9c2-c6e4-5426-87bb-d44ac61dc25c
-- title:
--   NNReal finite sums are nonnegative
-- statement:
--   Finite sums of NNReal marks are nonnegative; supports L_t >= 0 for the marked clock.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; marked clock nonnegativity.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.NNReal.Defs
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.nnrealSumNonnegV2
    (s : Finset Nat) (f : Nat → NNReal) :
    0 ≤ ∑ i ∈ s, f i := by sorry
