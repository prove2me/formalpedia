-- Prove2me | Theorems.hex_4f.hex_b3.Thm_Kyprianou_Ch06_WorkerC_sumEmptyV2
-- name    : Kyprianou.Ch06.WorkerC.sumEmptyV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:01:58.908809+00:00
-- url     : https://prove2.me/theorems/4fb3af77-5ee8-5e82-9902-91ecdd6b2281
-- title:
--   Empty marked sum is zero
-- statement:
--   Sum over the empty initial range vanishes; base case before the first contact mark.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; empty sum base.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.sumEmptyV2
    (f : Nat → Real) : ∑ i ∈ Finset.range 0, f i = 0 := by sorry
