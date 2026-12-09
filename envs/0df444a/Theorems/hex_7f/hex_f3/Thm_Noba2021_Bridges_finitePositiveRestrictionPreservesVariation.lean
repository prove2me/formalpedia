-- Prove2me | Theorems.hex_7f.hex_f3.Thm_Noba2021_Bridges_finitePositiveRestrictionPreservesVariation
-- name    : Noba2021.Bridges.finitePositiveRestrictionPreservesVariation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:37:15.102673+00:00
-- url     : https://prove2.me/theorems/7ff3c25d-635d-5dd9-bf21-23dfdb9ba3da
-- title:
--   Finite positive jumps do not affect the variation classification
-- statement:
--   The restriction to negative jump sizes is a Lévy measure, and deleting the positive finite-mass component preserves finiteness of the small-jump variation integral.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finitePositiveRestrictionPreservesVariation (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (hF : μ (Ioi 0) < ⊤) :
    IsLevyMeasure (μ.restrict (Iio 0)) ∧
    ((∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂μ) < ⊤ ↔
      (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂(μ.restrict (Iio 0))) < ⊤) := by sorry
