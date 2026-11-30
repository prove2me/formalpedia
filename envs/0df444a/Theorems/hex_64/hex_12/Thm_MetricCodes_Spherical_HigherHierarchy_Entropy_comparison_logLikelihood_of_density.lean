-- Prove2me | Theorems.hex_64.hex_12.Thm_MetricCodes_Spherical_HigherHierarchy_Entropy_comparison_logLikelihood_of_density
-- name    : MetricCodes.Spherical.HigherHierarchy.Entropy.comparison_logLikelihood_of_density
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:33.730806+00:00
-- url     : https://prove2.me/theorems/641294d8-c80c-421d-b3ab-30657418972a
-- title:
--   MetricCodes.Spherical.HigherHierarchy.Entropy.comparison_logLikelihood_of_density
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option autoImplicit false
open MetricCodes
open MetricCodes.Spherical
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
open MetricCodes.Spherical.HigherHierarchy MetricCodes.Spherical.HigherHierarchy.Entropy

theorem MetricCodes.Spherical.HigherHierarchy.Entropy.comparison_logLikelihood_of_density
    (hdensity : comparisonMeasure.rnDeriv arcsineMeasure =ᵐ[arcsineMeasure]
      fun t => ENNReal.ofReal (Real.pi * Real.sqrt t)) :
    llr comparisonMeasure arcsineMeasure =ᵐ[comparisonMeasure]
      fun t => Real.log Real.pi + Real.log t / 2 := by sorry
