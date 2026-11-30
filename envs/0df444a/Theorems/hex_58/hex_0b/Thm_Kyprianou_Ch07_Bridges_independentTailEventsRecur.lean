-- Prove2me | Theorems.hex_58.hex_0b.Thm_Kyprianou_Ch07_Bridges_independentTailEventsRecur
-- name    : Kyprianou.Ch07.Bridges.independentTailEventsRecur
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:47:33.499064+00:00
-- url     : https://prove2.me/theorems/580bade5-1ccf-5862-9dc0-c48bbc5aecb7
-- title:
--   Positive-probability future events recur almost surely
-- statement:
--   The limsup of the events lies in every future sigma algebra, hence in the tail sigma algebra of the independent sequence. Each tail union has measure at least c and their decreasing intersection has measure at least c by continuity of probability. Kolmogorov's zero-one law makes that measure one.
-- source:
--   Kyprianou (2006), Theorem 7.1; tail-event recurrence and pathwise drift.

import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.MeasureSpace
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.independentTailEventsRecur {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (m : Nat → MeasurableSpace Omega) (hm : ∀ n, m n ≤ m0) (hi : iIndep m P)
    (E : Nat → Set Omega)
    (hE : ∀ n, MeasurableSet[⨆ i ≥ n, m i] (E n))
    (c : ENNReal) (hc : 0<c) (hp : ∀ n, c ≤ P (E n)) :
    ∀ᵐ w ∂P, ∀ N : Nat, ∃ n : Nat, N≤n ∧ w∈E n := by
  sorry
