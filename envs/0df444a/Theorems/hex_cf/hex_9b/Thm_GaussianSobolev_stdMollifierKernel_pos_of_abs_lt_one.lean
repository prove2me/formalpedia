-- Prove2me | Theorems.hex_cf.hex_9b.Thm_GaussianSobolev_stdMollifierKernel_pos_of_abs_lt_one
-- name    : GaussianSobolev.stdMollifierKernel_pos_of_abs_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:09:51.048835+00:00
-- url     : https://prove2.me/theorems/cf9ba991-dcca-55ca-a64c-53085ca90f18
-- title:
--   Gaussian Sobolev: std Mollifier Kernel pos of abs lt one
-- statement:
--   The Gaussian Sobolev construction uses the std Mollifier Kernel pos of abs lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L291-L294
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L291-L294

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

theorem GaussianSobolev.stdMollifierKernel_pos_of_abs_lt_one {x : ℝ} (hx : |x| < 1) : 0 < stdMollifierKernel x := by sorry
