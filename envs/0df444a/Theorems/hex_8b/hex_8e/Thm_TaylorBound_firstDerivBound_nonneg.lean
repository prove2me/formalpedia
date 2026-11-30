-- Prove2me | Theorems.hex_8b.hex_8e.Thm_TaylorBound_firstDerivBound_nonneg
-- name    : TaylorBound.firstDerivBound_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:02.92805+00:00
-- url     : https://prove2.me/theorems/8b8ec02d-3e51-5f84-a9ba-dfa64119cee1
-- title:
--   Taylor Bound: first Deriv Bound nonneg
-- statement:
--   The Taylor Bound construction uses the first Deriv Bound nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L215-L217
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L215-L217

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

theorem TaylorBound.firstDerivBound_nonneg {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    0 ≤ firstDerivBound f hf := by sorry
