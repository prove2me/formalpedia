-- Prove2me | Theorems.hex_67.hex_48.Thm_Kyprianou_Ch06_weightedMarkRectanglesExtendToFiniteVector
-- name    : Kyprianou.Ch06.weightedMarkRectanglesExtendToFiniteVector
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T00:09:39.063726+00:00
-- url     : https://prove2.me/theorems/6748e3f3-965a-5031-b0e6-17a430bef548
-- title:
--   Weighted mark rectangles determine the finite mark measure
-- statement:
--   Finite-measure uniqueness on the generating pi-system of measurable rectangles extends the equality of weighted mark probabilities to every measurable event of the mark vector.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem weightedMarkRectanglesExtendToFiniteVector {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P] (k : Nat)
    (Y Z : Omega → Fin k → E) (hY : Measurable Y) (hZ : Measurable Z)
    (A B : Set Omega) (_hA : MeasurableSet A) (_hB : MeasurableSet B)
    (hrect : ∀ C : Fin k → Set E, (∀ i, MeasurableSet (C i)) →
      P (A ∩ {w | ∀ i, Y w i ∈ C i}) =
      P (B ∩ {w | ∀ i, Z w i ∈ C i})) :
    ∀ C : Set (Fin k → E), MeasurableSet C →
      P (A ∩ Y ⁻¹' C) = P (B ∩ Z ⁻¹' C) := by
  sorry
end Kyprianou.Ch06
