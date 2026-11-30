-- Prove2me | Theorems.hex_96.hex_e4.Thm_Kyprianou_Ch04_condExpAddCenteredIndependentV1
-- name    : Kyprianou.Ch04.condExpAddCenteredIndependentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:35:35.34367+00:00
-- url     : https://prove2.me/theorems/96e44fff-f136-4469-97e1-b071c69d5005
-- title:
--   condExpAddCenteredIndependentV1
-- statement:
--   A sum of a past-measurable integrable variable and an independent centred integrable increment has conditional expectation equal to the past variable.
-- source:
--   Kyprianou (2006), Exercise 4.5

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory
set_option autoImplicit false

theorem Kyprianou.Ch04.condExpAddCenteredIndependentV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (L G : MeasurableSpace Ω) (hL : L ≤ mΩ) (hG : G ≤ mΩ)
    (X Y Z : Ω → ℝ) (hX : StronglyMeasurable[G] X) (hY : StronglyMeasurable[L] Y)
    (hXi : Integrable X P) (hYi : Integrable Y P)
    (hmean : (∫ w, Y w ∂P) = 0) (hind : Indep L G P)
    (hZ : Z =ᵐ[P] X + Y) :
    P[Z | G] =ᵐ[P] X := by
  sorry
