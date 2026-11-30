-- Prove2me | Theorems.hex_7c.hex_58.Thm_GaussianSobolev_smoothCutoffR_support_subset
-- name    : GaussianSobolev.smoothCutoffR_support_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:09:50.443473+00:00
-- url     : https://prove2.me/theorems/7c58107a-6f4e-5b6a-a506-88a0b19914c9
-- title:
--   Gaussian Sobolev: smooth Cutoff R support subset
-- statement:
--   The Gaussian Sobolev construction uses the smooth Cutoff R support subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L241-L248
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L241-L248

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

theorem GaussianSobolev.smoothCutoffR_support_subset {R : ℝ} (hR : 0 < R) :
    Function.support (smoothCutoffR R : E n → ℝ) ⊆ Metric.closedBall 0 (2 * R) := by sorry
