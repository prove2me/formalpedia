-- Prove2me | Theorems.hex_c1.hex_f7.Thm_LogSobolev_entropy_congr
-- name    : LogSobolev.entropy_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:17.503797+00:00
-- url     : https://prove2.me/theorems/c1f7a513-f29b-51cf-b7f5-88ea8cf0add7
-- title:
--   Log Sobolev: entropy congr
-- statement:
--   If f = g a.e., then their entropies are equal.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L65-L73
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/Entropy.lean#L65-L73

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open LogSobolev
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem LogSobolev.entropy_congr {f g : Ω → ℝ}
    (hfg : f =ᵐ[μ] g) : entropy μ f = entropy μ g := by sorry
