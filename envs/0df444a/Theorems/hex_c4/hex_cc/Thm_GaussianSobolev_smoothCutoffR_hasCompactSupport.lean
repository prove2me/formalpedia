-- Prove2me | Theorems.hex_c4.hex_cc.Thm_GaussianSobolev_smoothCutoffR_hasCompactSupport
-- name    : GaussianSobolev.smoothCutoffR_hasCompactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:41.930183+00:00
-- url     : https://prove2.me/theorems/c4cc98a3-6a4b-59f1-a60b-fc442e0da832
-- title:
--   Gaussian Sobolev: smooth Cutoff R has Compact Support
-- statement:
--   The Gaussian Sobolev construction uses the smooth Cutoff R has Compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L250-L256
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L250-L256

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

theorem GaussianSobolev.smoothCutoffR_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (smoothCutoffR R : E n → ℝ) := by sorry
