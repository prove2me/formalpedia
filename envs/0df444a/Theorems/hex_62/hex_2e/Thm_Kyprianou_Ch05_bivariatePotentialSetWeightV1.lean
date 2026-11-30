-- Prove2me | Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch05_bivariatePotentialSetWeightV1
-- name    : Kyprianou.Ch05.bivariatePotentialSetWeightV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:04:48.849803+00:00
-- url     : https://prove2.me/theorems/622e1d73-3397-412b-936a-41d301625e85
-- title:
--   Bivariate potential measurable-set survival factorisation
-- statement:
--   The bivariate killed potential of a measurable set is the exponentially discounted time integral of the joint marginal probability.
-- source:
--   Kyprianou (2006), Chapter 5, bivariate renewal measure.

import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariatePotentialSetWeightV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η dX dY : ℝ) (Pi U : Measure (ℝ × ℝ))
    (h : Kyprianou.Ch05.IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (hU : Kyprianou.Ch05.IsBivariateKilledPotential P X Y death U)
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    U B = ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-η*t)) *
      P {w : Ω | (X t.toNNReal w,Y t.toNNReal w) ∈ B} ∂volume := by sorry
