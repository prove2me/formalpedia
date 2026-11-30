-- Prove2me | Theorems.hex_9a.hex_4c.Thm_LogSobolev_optimalU_mul_Y_eq_toReal
-- name    : LogSobolev.optimalU_mul_Y_eq_toReal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:29:17.228137+00:00
-- url     : https://prove2.me/theorems/9a4c0f40-b09c-5629-b667-e0ef51886927
-- title:
--   Log Sobolev: optimal U mul Y eq to Real
-- statement:
--   The Log Sobolev construction uses the optimal U mul Y eq to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L180-L186
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/DualityEntropy.lean#L180-L186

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

theorem LogSobolev.optimalU_mul_Y_eq_toReal (Y : Ω → ℝ) (mean : ℝ) (hY_nn : 0 ≤ Y) (ω : Ω) :
    ((optimalU Y mean ω) * (Y ω : EReal)).toReal = optimalU_mul_Y_toReal Y mean ω := by sorry
