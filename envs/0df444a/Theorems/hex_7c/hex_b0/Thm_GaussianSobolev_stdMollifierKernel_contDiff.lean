-- Prove2me | Theorems.hex_7c.hex_b0.Thm_GaussianSobolev_stdMollifierKernel_contDiff
-- name    : GaussianSobolev.stdMollifierKernel_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:10:06.019771+00:00
-- url     : https://prove2.me/theorems/7cb028ff-5139-500d-b2f1-5674bac135b7
-- title:
--   Gaussian Sobolev: std Mollifier Kernel cont Diff
-- statement:
--   The mollifier kernel is smooth (C^∞).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L434-L442
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L434-L442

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

theorem GaussianSobolev.stdMollifierKernel_contDiff : ContDiff ℝ (⊤ : ℕ∞) stdMollifierKernel := by sorry
