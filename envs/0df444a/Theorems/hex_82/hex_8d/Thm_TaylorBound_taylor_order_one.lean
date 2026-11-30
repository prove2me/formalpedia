-- Prove2me | Theorems.hex_82.hex_8d.Thm_TaylorBound_taylor_order_one
-- name    : TaylorBound.taylor_order_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:09.136502+00:00
-- url     : https://prove2.me/theorems/828d7179-3709-500c-acbb-839ba6b6d07f
-- title:
--   Taylor Bound: taylor order one
-- statement:
--   Taylor's theorem with Lagrange remainder for order 1 (giving second derivative term).
--       For a C² function and a < b:
--       f(b) = f(a) + f'(a)(b-a) + (1/2)f''(ξ)(b-a)² for some ξ ∈ (a, b).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L244-L275
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L244-L275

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

theorem TaylorBound.taylor_order_one {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a b : ℝ} (hab : a < b) :
    ∃ ξ ∈ Ioo a b,
    f b = f a + deriv f a * (b - a) + (1/2) * deriv (deriv f) ξ * (b - a)^2 := by sorry
