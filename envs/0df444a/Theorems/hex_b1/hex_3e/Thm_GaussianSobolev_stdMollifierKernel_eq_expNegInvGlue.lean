-- Prove2me | Theorems.hex_b1.hex_3e.Thm_GaussianSobolev_stdMollifierKernel_eq_expNegInvGlue
-- name    : GaussianSobolev.stdMollifierKernel_eq_expNegInvGlue
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:05.106124+00:00
-- url     : https://prove2.me/theorems/b13eeeef-9c64-5fb4-abc1-bbc295a9c316
-- title:
--   Gaussian Sobolev: std Mollifier Kernel eq exp Neg Inv Glue
-- statement:
--   stdMollifierKernel equals expNegInvGlue composed with 1 - x²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L411-L431
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L411-L431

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

theorem GaussianSobolev.stdMollifierKernel_eq_expNegInvGlue (x : ℝ) :
    stdMollifierKernel x = expNegInvGlue (1 - x^2) := by sorry
