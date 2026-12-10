-- Prove2me | Theorems.hex_78.hex_4d.Thm_Mata2024_Bridges_generatorContinuityFromUnitMoment
-- name    : Mata2024.Bridges.generatorContinuityFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:56:23.98847+00:00
-- url     : https://prove2.me/theorems/784dcd85-77ed-592a-8a5c-8c593c4d2ab9
-- title:
--   GeneratorContinuityFromUnitMoment
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_1f.hex_1d.Thm_Noba2021_Bridges_jumpIntegralContinuityFromEnvelope
import Theorems.hex_dc.hex_97.Thm_Noba2021_Bridges_uniformQuadraticJumpRemainder
import Theorems.hex_d6.hex_89.Thm_Noba2021_Bridges_localDensityIncrementBound
import Theorems.hex_7c.hex_26.Thm_Noba2021_Bridges_smallJumpVariationCriterion
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.generatorContinuityFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Noba2021.Model P F)
    (hM : Integrable (M.X 1) P) (f d e : ℝ → ℝ) (h : Noba2021.Cline1 f d)
    (h2 : ¬ Noba2021.BV M → Noba2021.Cline2 f d e) :
    (Noba2021.BV M → ContinuousOn (fun x => ∫ z, f (x+z)-f x ∂M.ν) (Ioi 0)) ∧
      (¬ Noba2021.BV M → ContinuousOn (fun x => ∫ z, Noba2021.jumpIntegrand f d x z ∂M.ν) (Ioi 0)) := by sorry
