-- Prove2me | Theorems.hex_75.hex_0e.Thm_Kyprianou_Ch06_geometricCountTailRectangleFactorisation
-- name    : Kyprianou.Ch06.geometricCountTailRectangleFactorisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:59:52.620617+00:00
-- url     : https://prove2.me/theorems/750e0525-a729-5887-82b2-630cbb1435ae
-- title:
--   Geometric count tail rectangle factorisation
-- statement:
--   Extend the rectangle factorisation on each atom of the count including infinity to the survival tail by countable disjoint additivity.
-- source:
--   Kyprianou (2006), Exercise 6.3

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Set Function
open scoped ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem geometricCountTailRectangleFactorisation {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Omega → WithTop Nat) (hZ : Measurable Z)
    (A : Set Omega) (hA : MeasurableSet A) (c : ENNReal)
    (h : ∀ z : WithTop Nat, P (A ∩ Z ⁻¹' {z}) = c * P (Z ⁻¹' {z}))
    (n : Nat) :
    P (A ∩ {w | (n : WithTop Nat) ≤ Z w}) =
      c * P {w | (n : WithTop Nat) ≤ Z w} := by
  sorry
end Kyprianou.Ch06
