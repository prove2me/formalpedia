-- Prove2me | Theorems.hex_4a.hex_3e.Thm_GaussianPoincare_rescaledDiff_bounded
-- name    : GaussianPoincare.rescaledDiff_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:14:43.178706+00:00
-- url     : https://prove2.me/theorems/4a3e730a-0de3-551d-a4d2-fdb3f7790706
-- title:
--   Gaussian Poincare: rescaled Diff bounded
-- statement:
--   The rescaled difference is bounded by the first derivative bound.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L629-L634
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/Limit.lean#L629-L634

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

theorem GaussianPoincare.rescaledDiff_bounded {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f)
    (n : ℕ) [NeZero n] (x : RademacherSpace n) :
    |rescaledDiff n f x| ≤ firstDerivBound f hf := by sorry
