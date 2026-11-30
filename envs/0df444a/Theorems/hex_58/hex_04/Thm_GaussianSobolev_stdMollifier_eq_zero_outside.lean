-- Prove2me | Theorems.hex_58.hex_04.Thm_GaussianSobolev_stdMollifier_eq_zero_outside
-- name    : GaussianSobolev.stdMollifier_eq_zero_outside
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:09:16.574975+00:00
-- url     : https://prove2.me/theorems/580499f3-9799-578a-a858-1934391411e6
-- title:
--   Gaussian Sobolev: std Mollifier eq zero outside
-- statement:
--   The Gaussian Sobolev construction uses the std Mollifier eq zero outside property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L460-L463
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L460-L463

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

theorem GaussianSobolev.stdMollifier_eq_zero_outside {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) :
    stdMollifier x = 0 := by sorry
