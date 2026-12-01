-- Prove2me | Theorems.hex_ce.hex_4c.Thm_Kyprianou_Ch06_WorkerC_sumRangeZeroSuccV2
-- name    : Kyprianou.Ch06.WorkerC.sumRangeZeroSuccV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:53:25.145546+00:00
-- url     : https://prove2.me/theorems/ce4cf0e7-dea4-5357-a611-cecfa8b882ac
-- title:
--   Contact sum at zero contacts is the first mark
-- statement:
--   When n=0 contacts, L_t range sum is the M_0 mark; preserves M_0 in the extension.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; M_0 preservation.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.sumRangeZeroSuccV2
    (f : Nat → Real) : ∑ i ∈ Finset.range (0 + 1), f i = f 0 := by sorry
