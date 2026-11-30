-- Prove2me | Theorems.hex_60.hex_e6.Thm_LipschitzConcentration_norm_integrable_stdGaussianPi
-- name    : LipschitzConcentration.norm_integrable_stdGaussianPi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:15.571898+00:00
-- url     : https://prove2.me/theorems/60e634b2-60a5-5d33-b48c-db2f5c09611c
-- title:
--   Lipschitz Concentration: norm integrable std Gaussian Pi
-- statement:
--   Norm of Gaussian vector has finite moments
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L72-L86
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean#L72-L86

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
open LipschitzConcentration
variable {n : ℕ}

theorem LipschitzConcentration.norm_integrable_stdGaussianPi :
    Integrable (fun w : Fin n → ℝ => ‖w‖) (GaussianMeasure.stdGaussianPi n) := by sorry
