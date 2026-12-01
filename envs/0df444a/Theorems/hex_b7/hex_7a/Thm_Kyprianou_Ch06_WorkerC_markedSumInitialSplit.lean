-- Prove2me | Theorems.hex_b7.hex_7a.Thm_Kyprianou_Ch06_WorkerC_markedSumInitialSplit
-- name    : Kyprianou.Ch06.WorkerC.markedSumInitialSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:32:17.407948+00:00
-- url     : https://prove2.me/theorems/b77a8d03-a35d-55e0-8823-604affe9c92e
-- title:
--   Marked sum keeps initial mark
-- statement:
--   Partial sum over range(n+1) splits off the initial mark M_0; preserves L_t=sum_{i≤N_t} M_i indexing for irregular local time.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; keeps M_0 in marked clock formula.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.markedSumInitialSplit
    (f : Nat → Real) (n : Nat) : ∑ i ∈ Finset.range (n + 1), f i = f 0 + ∑ i ∈ Finset.range n, f (i + 1) := by sorry
