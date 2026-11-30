-- Prove2me | Theorems.hex_67.hex_52.Thm_GaussianSobolev_stdMollifierEps_support
-- name    : GaussianSobolev.stdMollifierEps_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:42.371136+00:00
-- url     : https://prove2.me/theorems/6752b3d5-d2bc-5c32-bfd3-80a0d6dd6689
-- title:
--   Gaussian Sobolev: std Mollifier Eps support
-- statement:
--   The Gaussian Sobolev construction uses the std Mollifier Eps support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L539-L559
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L539-L559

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

theorem GaussianSobolev.stdMollifierEps_support {ε : ℝ} (hε : 0 < ε) :
    Function.support (stdMollifierEps ε) ⊆ Set.Ioo (-ε) ε := by sorry
