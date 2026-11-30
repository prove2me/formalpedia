-- Prove2me | Theorems.hex_bf.hex_5d.Thm_TaylorBound_integrable_deriv_sq
-- name    : TaylorBound.integrable_deriv_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:38.491691+00:00
-- url     : https://prove2.me/theorems/bf5df3e3-66db-59ae-8a54-2d79bc4e9017
-- title:
--   Taylor Bound: integrable deriv sq
-- statement:
--   Integrability of the derivative squared.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L553-L564
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L553-L564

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

theorem TaylorBound.integrable_deriv_sq (n : ℕ) {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Integrable (fun x : RademacherSpace n => (deriv f (rademacherSumProd n x))^2)
      (rademacherProductMeasure n) := by sorry
