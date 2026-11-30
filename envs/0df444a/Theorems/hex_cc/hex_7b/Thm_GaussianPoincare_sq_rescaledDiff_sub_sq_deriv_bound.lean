-- Prove2me | Theorems.hex_cc.hex_7b.Thm_GaussianPoincare_sq_rescaledDiff_sub_sq_deriv_bound
-- name    : GaussianPoincare.sq_rescaledDiff_sub_sq_deriv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:16:33.307149+00:00
-- url     : https://prove2.me/theorems/cc7bdad7-5ab2-5293-a7a4-9ea59c7adc91
-- title:
--   Gaussian Poincare: sq rescaled Diff sub sq deriv bound
-- statement:
--   The difference between the rescaled difference squared and (f'(Sₙ))² is O(1/√n).
--   This is the key estimate: |g² - (f'(Sₙ))²| ≤ 4KC'/√n where K = sup|f''|, C' = sup|f'|.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L638-L725
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L638-L725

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

theorem GaussianPoincare.sq_rescaledDiff_sub_sq_deriv_bound {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (n : ℕ) [NeZero n] (x : RademacherSpace n) (hx : x 0 = 1 ∨ x 0 = -1) :
    |(rescaledDiff n f x)^2 - (deriv f (rademacherSumProd n x))^2| ≤
    4 * secondDerivBound f hf * firstDerivBound f hf / Real.sqrt n := by sorry
