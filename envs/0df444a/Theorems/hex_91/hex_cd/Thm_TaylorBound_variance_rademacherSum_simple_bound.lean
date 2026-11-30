-- Prove2me | Theorems.hex_91.hex_cd.Thm_TaylorBound_variance_rademacherSum_simple_bound
-- name    : TaylorBound.variance_rademacherSum_simple_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:48.407024+00:00
-- url     : https://prove2.me/theorems/91cd52da-363d-57f0-8d8f-b75a0187707b
-- title:
--   Taylor Bound: variance rademacher Sum simple bound
-- statement:
--   **Main Theorem (Simplified)**: A variance bound using the first derivative bound.
--
--   For `f ∈ C_c²(ℝ)` and C' = sup|f'|:
--     Var(f(Sₙ)) ≤ C'²
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L584-L631
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L584-L631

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

theorem TaylorBound.variance_rademacherSum_simple_bound {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    variance (fun x : RademacherSpace n => f (rademacherSumProd n x)) (rademacherProductMeasure n) ≤
    (firstDerivBound f hf)^2 := by sorry
