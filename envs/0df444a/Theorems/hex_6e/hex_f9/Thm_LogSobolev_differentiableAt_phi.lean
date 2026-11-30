-- Prove2me | Theorems.hex_6e.hex_f9.Thm_LogSobolev_differentiableAt_phi
-- name    : LogSobolev.differentiableAt_phi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:57:05.721551+00:00
-- url     : https://prove2.me/theorems/6ef9b05f-b719-5f01-9426-bdb804ca0a62
-- title:
--   Log Sobolev: differentiable At phi
-- statement:
--   The Log Sobolev construction uses the differentiable At phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L94-L96
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L94-L96

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev

theorem LogSobolev.differentiableAt_phi {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ phi t := by sorry
