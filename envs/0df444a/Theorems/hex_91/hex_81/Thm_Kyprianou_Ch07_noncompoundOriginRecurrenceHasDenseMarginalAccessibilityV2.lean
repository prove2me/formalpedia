-- Prove2me | Theorems.hex_91.hex_81.Thm_Kyprianou_Ch07_noncompoundOriginRecurrenceHasDenseMarginalAccessibilityV2
-- name    : Kyprianou.Ch07.noncompoundOriginRecurrenceHasDenseMarginalAccessibilityV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:29:28.510388+00:00
-- url     : https://prove2.me/theorems/91817219-b8ce-5770-a89e-5bcd64d26699
-- title:
--   Kyprianou.Ch07.noncompoundOriginRecurrenceHasDenseMarginalAccessibilityV2
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.noncompoundOriginRecurrenceHasDenseMarginalAccessibilityV2 from oversized parent candidate 420ea6235472b6ffca605d2a0d3e56815c78258eb63ae3b2f83304f9ab0d8fc1.
-- source:
--   candidate-decomposition:c3e35947-490a-5716-8b45-ac9732adddbe:420ea6235472b6ffca605d2a0d3e56815c78258eb63ae3b2f83304f9ab0d8fc1

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.noncompoundOriginRecurrenceHasDenseMarginalAccessibilityV2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNC : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (h0 : ∀ᵐ w ∂P, ∀ a : ℝ, 0 < a →
      ∀ T : NNReal, ∃ t ≥ T, |X t w| < a) :
    ∀ x ε : ℝ, 0 < ε → ∃ t : NNReal, 0 < P {w | |X t w - x| < ε} := by sorry
