-- Prove2me | Theorems.hex_87.hex_85.Thm_Kyprianou_Ch09_McKean_perpetualInfimumAndRegularityObservables
-- name    : Kyprianou.Ch09.McKean.perpetualInfimumAndRegularityObservables
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:54:31.888116+00:00
-- url     : https://prove2.me/theorems/87853cdf-e0fe-5417-b3f4-e0875e0359f3
-- title:
--   Measurable perpetual infimum and immediate negative entry
-- statement:
--   For right-continuous paths use the countable dense time evaluations to observe the finite perpetual infimum and entry into the negative half-line immediately after zero.
-- source:
--   Kyprianou (2006), Chapter 9.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.LeftRightNhds

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Countable observations suffice both for the perpetual infimum of a
bounded-below right-continuous path and for immediate negative entrance. -/

theorem Kyprianou.Ch09.McKean.perpetualInfimumAndRegularityObservables :
    ∃ J : (ℝ≥0 → ℝ) → ℝ, ∃ S : Set (ℝ≥0 → ℝ), Measurable J ∧ MeasurableSet S ∧
      (∀ f, (∀ t, ContinuousWithinAt f (Ici t) t) → BddBelow (range f) →
        J f = sInf (range f)) ∧
      (∀ f, (∀ t, ContinuousWithinAt f (Ici t) t) →
        (f ∈ S ↔ ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ f t < 0)) := by sorry
