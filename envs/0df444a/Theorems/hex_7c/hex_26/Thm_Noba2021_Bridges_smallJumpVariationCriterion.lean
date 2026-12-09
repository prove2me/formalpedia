-- Prove2me | Theorems.hex_7c.hex_26.Thm_Noba2021_Bridges_smallJumpVariationCriterion
-- name    : Noba2021.Bridges.smallJumpVariationCriterion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T13:22:34.648582+00:00
-- url     : https://prove2.me/theorems/7c2663db-0898-5ef6-9e5b-2d62b2b829c0
-- title:
--   Small-jump absolute integrability criterion
-- statement:
--   Finite integral of absolute small jumps is equivalent to integrability of the truncated absolute jump size under a Lévy measure.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.smallJumpVariationCriterion (μ : Measure ℝ) (hμ : IsLevyMeasure μ) :
    (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂μ) < ⊤ ↔
      Integrable (fun z : ℝ => min 1 |z|) μ := by sorry
