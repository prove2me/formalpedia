-- Prove2me | Theorems.hex_c3.hex_52.Thm_GaussianSobolev_stdMollifierKernel_eq_zero_outside
-- name    : GaussianSobolev.stdMollifierKernel_eq_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:10.931135+00:00
-- url     : https://prove2.me/theorems/c352a5d8-d65b-514c-93ba-3bacd6018927
-- title:
--   Gaussian Sobolev: std Mollifier Kernel eq zero outside
-- statement:
--   The Gaussian Sobolev construction uses the std Mollifier Kernel eq zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L449-L458
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L449-L458

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.stdMollifierKernel_eq_zero_outside {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    stdMollifierKernel x = 0 := by sorry
