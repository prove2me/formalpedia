-- Prove2me | Theorems.hex_9b.hex_46.Thm_GaussianSobolev_smoothCutoffR_tendsto_one
-- name    : GaussianSobolev.smoothCutoffR_tendsto_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:11:05.282924+00:00
-- url     : https://prove2.me/theorems/9b4643e3-cae8-54d0-ad39-8994893e645f
-- title:
--   Gaussian Sobolev: smooth Cutoff R tendsto one
-- statement:
--   For any fixed x, smoothCutoffR R x → 1 as R → ∞.
--       Proof: For R > ‖x‖, we have ‖x‖/R < 1, so smoothCutoff(‖x‖/R) = 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L260-L269
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Defs.lean#L260-L269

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

theorem GaussianSobolev.smoothCutoffR_tendsto_one (x : E n) :
    Filter.Tendsto (fun R => smoothCutoffR R x) Filter.atTop (nhds 1) := by sorry
