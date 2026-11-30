-- Prove2me | Theorems.hex_bd.hex_b8.Thm_LogSobolev_differentiableAt_deriv_rothausDefect
-- name    : LogSobolev.differentiableAt_deriv_rothausDefect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:51.873315+00:00
-- url     : https://prove2.me/theorems/bdb8875d-99b1-5860-bf70-bf23cdf45026
-- title:
--   Log Sobolev: differentiable At deriv rothaus Defect
-- statement:
--   Differentiability of deriv rothausDefect on (-1, 1)
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L599-L618
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L599-L618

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

theorem LogSobolev.differentiableAt_deriv_rothausDefect {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (deriv rothausDefect) t := by sorry
