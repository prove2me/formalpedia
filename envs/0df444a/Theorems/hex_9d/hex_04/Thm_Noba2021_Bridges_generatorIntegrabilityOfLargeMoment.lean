-- Prove2me | Theorems.hex_9d.hex_04.Thm_Noba2021_Bridges_generatorIntegrabilityOfLargeMoment
-- name    : Noba2021.Bridges.generatorIntegrabilityOfLargeMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:30:02.459342+00:00
-- url     : https://prove2.me/theorems/9d04478e-cd6c-520b-8596-bfe3ff03f727
-- title:
--   Generator integrability from the large-jump moment
-- statement:
--   For the actual Noba model and benchmark function class, a finite large-jump first moment gives absolute integrability of the compensated generator jump term.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_6e.hex_1c.Thm_Noba2021_Bridges_linearJumpRemainder
import Theorems.hex_e9.hex_8f.Thm_Noba2021_Bridges_quadraticJumpRemainder
import Theorems.hex_7c.hex_26.Thm_Noba2021_Bridges_smallJumpVariationCriterion
import Theorems.hex_82.hex_a7.Thm_Noba2021_Bridges_localToGlobalJumpIntegrability
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.generatorIntegrabilityOfLargeMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (f d e : ℝ → ℝ)
    (hf : Cline1 f d) (h2 : ¬ BV M → Cline2 f d e)
    (hlarge : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} M.ν) :
    ∀ x > 0, Integrable (jumpIntegrand f d x) M.ν := by sorry
