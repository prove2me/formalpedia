-- Prove2me | Theorems.hex_6a.hex_8e.Thm_Kyprianou_Ch06_rationalPathInfimumMeasurableLowerBound
-- name    : Kyprianou.Ch06.rationalPathInfimumMeasurableLowerBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:00:01.663658+00:00
-- url     : https://prove2.me/theorems/6a8e93bc-30d0-51cc-a8ad-3486a0ad041a
-- title:
--   Measurable rational path infimum is a lower bound on right-continuous paths
-- statement:
--   The rational-coordinate infimum functional on nonnegative-time real paths is measurable on the coordinate product sigma algebra. On any right-continuous bounded-below path it is a lower bound at every time.
-- source:
--   Kyprianou (2006), Exercise 6.5; measurable stationary future infimum.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem rationalPathInfimumMeasurableLowerBound :
    let g : (NNReal → ℝ) → ℝ := fun f => ⨅ q : ℚ, f ((q:ℝ).toNNReal)
    Measurable g ∧
    ∀ f : NNReal → ℝ, BddBelow (range f) →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, g f ≤ f t := by
  sorry
end Kyprianou.Ch06
