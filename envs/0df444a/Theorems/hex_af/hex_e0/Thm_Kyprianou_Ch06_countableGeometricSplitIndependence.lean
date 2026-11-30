-- Prove2me | Theorems.hex_af.hex_e0.Thm_Kyprianou_Ch06_countableGeometricSplitIndependence
-- name    : Kyprianou.Ch06.countableGeometricSplitIndependence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:41:47.639269+00:00
-- url     : https://prove2.me/theorems/afe0b984-5184-51b8-a3d5-bde3bcd57af4
-- title:
--   Countable geometric split independence
-- statement:
--   If every split-time atom of a joint law has a common product weight, summing over the two count indices gives independence of the corresponding random variables.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii), solutions p. 335

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Set Function
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem countableGeometricSplitIndependence {Omega E F : Type} [MeasurableSpace Omega]
    [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : Omega → E) (V : Omega → F)
    (K L : Omega → Nat)
    (hK : Measurable K) (hL : Measurable L)
    (hU : Measurable U) (hV : Measurable V)
    (a : Set E → Nat → ENNReal) (b : Set F → Nat → ENNReal)
    (c : ENNReal)
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ k l,
      P {w | K w = k ∧ L w = l ∧ U w ∈ A ∧ V w ∈ B} =
        c * a A k * b B l) :
    ∀ A B, MeasurableSet A → MeasurableSet B →
      P {w | U w ∈ A ∧ V w ∈ B} =
        P {w | U w ∈ A} * P {w | V w ∈ B} := by
  sorry
end Kyprianou.Ch06
