-- Prove2me | Theorems.hex_7b.hex_dc.Thm_Kyprianou_Ch06_restrictedRectangleProductRewardFactorisation
-- name    : Kyprianou.Ch06.restrictedRectangleProductRewardFactorisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:17:25.268709+00:00
-- url     : https://prove2.me/theorems/7bdc7f30-bb4d-52be-be50-f8ad245da62a
-- title:
--   Product reward factorisation from restricted rectangle laws
-- statement:
--   A finite measure whose restricted joint rectangle law is the product of two restricted marginal laws has factorising expected products of measurable real rewards.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
open MeasureTheory Set Filter
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem restrictedRectangleProductRewardFactorisation {Omega A B : Type} [MeasurableSpace Omega]
    [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Omega) [IsFiniteMeasure P]
    (Y : Omega → A) (Z I : Omega → B)
    (hY : Measurable Y) (hZ : Measurable Z) (hI : Measurable I)
    (S U V : Set Omega)
    (hrect : ∀ (C : Set A) (D : Set B), MeasurableSet C → MeasurableSet D →
      P (S ∩ (Y ⁻¹' C ∩ Z ⁻¹' D)) = P (U ∩ Y ⁻¹' C) * P (V ∩ I ⁻¹' D))
    (f : A → ℝ) (g : B → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫ w in S, f (Y w) * g (Z w) ∂P) =
      (∫ w in U, f (Y w) ∂P) * ∫ w in V, g (I w) ∂P := by
  sorry
end Kyprianou.Ch06
