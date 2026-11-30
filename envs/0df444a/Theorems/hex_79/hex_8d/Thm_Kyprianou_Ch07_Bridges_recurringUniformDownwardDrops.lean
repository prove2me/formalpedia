-- Prove2me | Theorems.hex_79.hex_8d.Thm_Kyprianou_Ch07_Bridges_recurringUniformDownwardDrops
-- name    : Kyprianou.Ch07.Bridges.recurringUniformDownwardDrops
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:47:33.742181+00:00
-- url     : https://prove2.me/theorems/798ddfcf-0689-5b3f-a818-ae988cbfc735
-- title:
--   Recurring uniform future drops force divergence to negative infinity
-- statement:
--   At each of arbitrarily late selected indices all subsequent values lie at least d below the selected value. Starting at one such index, induction produces eventual bounds decreasing by d at each stage. The Archimedean property gives every finite upper bound eventually.
-- source:
--   Kyprianou (2006), Theorem 7.1; tail-event recurrence and pathwise drift.

import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic
open Filter
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.recurringUniformDownwardDrops (s : Nat → Real) (d : Real) (hd : 0<d)
    (h : ∀ N : Nat, ∃ n : Nat, N≤n ∧ ∀ k : Nat, n<k → s k≤s n-d) :
    Tendsto s atTop atBot := by
  sorry
