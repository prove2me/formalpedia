-- Prove2me | Theorems.hex_52.hex_83.Thm_TaylorBound_taylor_order_one_neg
-- name    : TaylorBound.taylor_order_one_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:31.387782+00:00
-- url     : https://prove2.me/theorems/5283ad6a-9aed-5a80-bb91-a41e1daa65d6
-- title:
--   Taylor Bound: taylor order one neg
-- statement:
--   Taylor's theorem for b < a: there exists ξ in (b, a) such that
--       f(b) = f(a) + f'(a)(b-a) + (1/2)f''(ξ)(b-a)².
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L279-L338
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L279-L338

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

theorem TaylorBound.taylor_order_one_neg {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b : ℝ} (hba : b < a) :
    ∃ ξ ∈ Ioo b a,
    f b = f a + deriv f a * (b - a) + (1/2) * deriv (deriv f) ξ * (b - a)^2 := by sorry
