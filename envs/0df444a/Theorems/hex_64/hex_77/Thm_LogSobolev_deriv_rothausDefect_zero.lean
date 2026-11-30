-- Prove2me | Theorems.hex_64.hex_77.Thm_LogSobolev_deriv_rothausDefect_zero
-- name    : LogSobolev.deriv_rothausDefect_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:44.581584+00:00
-- url     : https://prove2.me/theorems/647740c2-1af8-5b06-b6c1-ad012f6b3f2f
-- title:
--   Log Sobolev: deriv rothaus Defect zero
-- statement:
--   The derivative of rothausDefect at 0 is 0
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L485-L488
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TwoPoint.lean#L485-L488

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

theorem LogSobolev.deriv_rothausDefect_zero : deriv rothausDefect 0 = 0 := by sorry
