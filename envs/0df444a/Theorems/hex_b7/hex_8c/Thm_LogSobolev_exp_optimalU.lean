-- Prove2me | Theorems.hex_b7.hex_8c.Thm_LogSobolev_exp_optimalU
-- name    : LogSobolev.exp_optimalU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:52.859533+00:00
-- url     : https://prove2.me/theorems/b78c21a6-6446-5940-ac8f-d88643fb700d
-- title:
--   Log Sobolev: exp optimal U
-- statement:
--   exp of optimalU: equals Y/mean when Y > 0, equals 0 when Y ≤ 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L88-L95
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L88-L95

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
omit [MeasurableSpace Ω]

theorem LogSobolev.exp_optimalU (Y : Ω → ℝ) (mean : ℝ) (hmean : 0 < mean) (ω : Ω) :
    (optimalU Y mean ω).exp = if 0 < Y ω then ENNReal.ofReal (Y ω / mean) else 0 := by sorry
