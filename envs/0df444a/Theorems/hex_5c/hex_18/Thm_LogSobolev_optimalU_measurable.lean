-- Prove2me | Theorems.hex_5c.hex_18.Thm_LogSobolev_optimalU_measurable
-- name    : LogSobolev.optimalU_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:49.890518+00:00
-- url     : https://prove2.me/theorems/5c183b60-5ee0-552b-aaa2-1adddd991edf
-- title:
--   Log Sobolev: optimal U measurable
-- statement:
--   Measurability of optimalU
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L78-L84
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L78-L84

import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Definitions.hex_49.hex_02.Def_SLT_GaussianLSI_DualityEntropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.optimalU_measurable (Y : Ω → ℝ) (hY_meas : Measurable Y) (mean : ℝ) :
    Measurable (optimalU Y mean) := by sorry
