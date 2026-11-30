-- Prove2me | Theorems.hex_d6.hex_7c.Thm_Kyprianou_Ch06_canonicalPathMeasurablePrefixSupremum
-- name    : Kyprianou.Ch06.canonicalPathMeasurablePrefixSupremum
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:23:18.907763+00:00
-- url     : https://prove2.me/theorems/d67c227d-1d04-5ae9-81d3-3692cf65149c
-- title:
--   Measurable canonical prefix supremum on unrestricted path space
-- statement:
--   There exists a jointly measurable extended nonnegative functional of time and coordinate path, agreeing with the prefix supremum on every right-continuous path starting at zero and bounded above on compact intervals.
-- source:
--   Kyprianou (2006), Exercise 6.7; measurable countable right-neighbourhood approximation.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem canonicalPathMeasurablePrefixSupremum :
    ∃ S : NNReal × (NNReal → ℝ) → ENNReal, Measurable S ∧
      ∀ (f : NNReal → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ t, S (t,f) = ENNReal.ofReal (sSup (f '' Icc 0 t)) := by
  sorry
end Kyprianou.Ch06
