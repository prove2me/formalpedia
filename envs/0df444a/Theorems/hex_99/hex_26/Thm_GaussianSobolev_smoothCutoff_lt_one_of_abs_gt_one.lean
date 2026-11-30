-- Prove2me | Theorems.hex_99.hex_26.Thm_GaussianSobolev_smoothCutoff_lt_one_of_abs_gt_one
-- name    : GaussianSobolev.smoothCutoff_lt_one_of_abs_gt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:16.11896+00:00
-- url     : https://prove2.me/theorems/9926d41a-b69b-5e32-9806-05a7f122e991
-- title:
--   Gaussian Sobolev: smooth Cutoff lt one of abs gt one
-- statement:
--   The smooth cutoff is strictly less than 1 for |x| > 1.
--
--       Proof strategy:
--       - If 1 < |x|, then 2 - |x| < 1
--       - `Real.smoothTransition` is strictly less than 1 on inputs < 1
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L164-L168
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L164-L168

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

theorem GaussianSobolev.smoothCutoff_lt_one_of_abs_gt_one {x : ℝ} (hx1 : 1 < |x|) :
    smoothCutoff x < 1 := by sorry
