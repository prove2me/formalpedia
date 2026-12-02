-- Prove2me | Theorems.hex_a1.hex_ca.Thm_Kyprianou_Ch06_WorkerC_sumRangeTwoV2
-- name    : Kyprianou.Ch06.WorkerC.sumRangeTwoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:51:58.30796+00:00
-- url     : https://prove2.me/theorems/a1ca92b0-bd94-565d-a6eb-33e5e48b5a54
-- title:
--   Two-mark sum unfolding
-- statement:
--   Sum over range 2 unfolds to the first two marks; two-step base for L_t sums keeping M_0.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; marked two-term base.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.sumRangeTwoV2
    (f : Nat → Real) : ∑ i ∈ Finset.range 2, f i = f 0 + f 1 := by sorry
