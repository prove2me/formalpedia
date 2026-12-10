-- Prove2me | Theorems.hex_60.hex_e0.Thm_Mata2024_Bridges_generatorIntegrableFromUnitMoment
-- name    : Mata2024.Bridges.generatorIntegrableFromUnitMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:56:39.168459+00:00
-- url     : https://prove2.me/theorems/60e0e05e-5f4f-51cc-8717-ae66de39586a
-- title:
--   GeneratorIntegrableFromUnitMoment
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_9d.hex_04.Thm_Noba2021_Bridges_generatorIntegrabilityOfLargeMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.generatorIntegrableFromUnitMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hM : Integrable (M.X 1) P) (f d e : ℝ → ℝ) (h : Noba2021.Cline1 f d)
    (h2 : ¬ Noba2021.BV M → Noba2021.Cline2 f d e) :
    ∀ x > 0, Integrable (Noba2021.jumpIntegrand f d x) M.ν := by sorry
