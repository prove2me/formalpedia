-- Prove2me | Theorems.hex_db.hex_52.Thm_GaussianPoincare_tendsto_error_term_1
-- name    : GaussianPoincare.tendsto_error_term_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:27.212104+00:00
-- url     : https://prove2.me/theorems/db526c1a-3e23-5735-80ca-cc8646e9cc46
-- title:
--   Gaussian Poincare: tendsto error term 1
-- statement:
--   The error term 4K²/n tends to 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L388-L397
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L388-L397

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound

theorem GaussianPoincare.tendsto_error_term_1 (K : ℝ) :
    Tendsto (fun n : ℕ => 4 * K^2 / (n + 1 : ℝ)) atTop (𝓝 0) := by sorry
