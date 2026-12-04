-- Prove2me | Theorems.hex_83.hex_13.Thm_Kyprianou_Ch07_originReturnsAndMarginalAccessibilityImplyAllPointVisitsV2
-- name    : Kyprianou.Ch07.originReturnsAndMarginalAccessibilityImplyAllPointVisitsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:31.488443+00:00
-- url     : https://prove2.me/theorems/8313ab8a-2096-5623-9127-4e7e6de24a52
-- title:
--   Kyprianou.Ch07.originReturnsAndMarginalAccessibilityImplyAllPointVisitsV2
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.originReturnsAndMarginalAccessibilityImplyAllPointVisitsV2 from oversized parent candidate 420ea6235472b6ffca605d2a0d3e56815c78258eb63ae3b2f83304f9ab0d8fc1.
-- source:
--   candidate-decomposition:c3e35947-490a-5716-8b45-ac9732adddbe:420ea6235472b6ffca605d2a0d3e56815c78258eb63ae3b2f83304f9ab0d8fc1

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.originReturnsAndMarginalAccessibilityImplyAllPointVisitsV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (h0 : ∀ᵐ w ∂P, ∀ a : ℝ, 0 < a →
      ∀ T : NNReal, ∃ t ≥ T, |X t w| < a)
    (hAcc : ∀ x ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < P {w | |X t w - x| < ε}) :
    ∀ x : ℝ, ∀ᵐ w ∂P, ∀ epsilon : ℝ, 0 < epsilon →
      ∀ T : NNReal, ∃ t ≥ T, |X t w - x| < epsilon := by sorry
