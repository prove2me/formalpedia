-- Prove2me | Theorems.hex_ce.hex_c8.Thm_Kyprianou_Ch07_Bridges_futureSupremumRecursion
-- name    : Kyprianou.Ch07.Bridges.futureSupremumRecursion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:33:12.217454+00:00
-- url     : https://prove2.me/theorems/cec8edf4-8b18-5c76-a03f-6ceaa62ce6fa
-- title:
--   Finite future increment suprema satisfy the reflected walk recursion
-- statement:
--   The shifted future supremum is the least nonnegative upper bound of the shifted coordinates. A bounded-above original path makes every extended supremum finite. Separating the zero coordinate from the positive indices gives the exact maximum recursion.
-- source:
--   Kyprianou (2006), Theorem 7.2(iii); stationary future supremum argument.

import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.futureSupremumRecursion (s : Nat → Real) (hs : BddAbove (range s)) :
    let M (n : Nat) := (⨆ k : Nat, ENNReal.ofReal (s (n+k)-s n)).toReal
    ∀ n : Nat, 0≤M n ∧ M n=max 0 (s (n+1)-s n+M (n+1)) := by
  sorry
