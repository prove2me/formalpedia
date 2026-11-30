-- Prove2me | Theorems.hex_b0.hex_02.Thm_TaylorBound_sq_deviation_sum_ae
-- name    : TaylorBound.sq_deviation_sum_ae
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:22:30.01307+00:00
-- url     : https://prove2.me/theorems/b0021177-6617-54b4-89e4-946c00bd0200
-- title:
--   Taylor Bound: sq deviation sum ae
-- statement:
--   Almost everywhere version: the sum of squared deviations equals 4/n.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L71-L76
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L71-L76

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

theorem TaylorBound.sq_deviation_sum_ae :
    ∀ᵐ x ∂(rademacherProductMeasure n),
    (aPlusProd n 0 x - rademacherSumProd n x)^2 +
    (aMinusProd n 0 x - rademacherSumProd n x)^2 = 4 / n := by sorry
