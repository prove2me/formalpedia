-- Prove2me | Theorems.hex_bc.hex_09.Thm_Kyprianou_Ch06_WorkerC_sumRangeSingleV2
-- name    : Kyprianou.Ch06.WorkerC.sumRangeSingleV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T06:59:47.78016+00:00
-- url     : https://prove2.me/theorems/bc093db9-d529-5d58-90a6-f14316803d14
-- title:
--   Range sum increment is last mark
-- statement:
--   Extending the marked sum by one contact adds exactly the new mark; increment step for L_t.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; marked increment.

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.sumRangeSingleV2
    (f : Nat → Real) (n : Nat) : (∑ i ∈ Finset.range (n + 1), f i) - ∑ i ∈ Finset.range n, f i = f n := by sorry
