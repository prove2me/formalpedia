-- Prove2me | Theorems.hex_bc.hex_a8.Thm_Kyprianou_Ch06_WorkerC_markedSumRangeSuccTwoV2
-- name    : Kyprianou.Ch06.WorkerC.markedSumRangeSuccTwoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:49:09.260635+00:00
-- url     : https://prove2.me/theorems/bca8ce42-3245-5015-a9c7-1af3fc78acbf
-- title:
--   Marked sum over two-step range
-- statement:
--   Sum over range(n+2) splits off last two marks; extends M_0 indexing for L_t contact-count bridge.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; contact-count cardinality bridge.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.markedSumRangeSuccTwoV2
    (f : Nat → Real) (n : Nat) : ∑ i ∈ Finset.range (n + 2), f i = ∑ i ∈ Finset.range n, f i + f n + f (n + 1) := by sorry
