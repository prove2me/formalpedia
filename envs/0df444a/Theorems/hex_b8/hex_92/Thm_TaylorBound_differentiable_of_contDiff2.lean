-- Prove2me | Theorems.hex_b8.hex_92.Thm_TaylorBound_differentiable_of_contDiff2
-- name    : TaylorBound.differentiable_of_contDiff2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:01:52.086178+00:00
-- url     : https://prove2.me/theorems/b892337e-7ce9-510c-8622-8c96f4745889
-- title:
--   Taylor Bound: differentiable of cont Diff2
-- statement:
--   A C² function is differentiable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L231-L233
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L231-L233

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]

theorem TaylorBound.differentiable_of_contDiff2 {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ f := by sorry
