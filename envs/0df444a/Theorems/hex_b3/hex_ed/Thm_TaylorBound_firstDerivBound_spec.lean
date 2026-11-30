-- Prove2me | Theorems.hex_b3.hex_ed.Thm_TaylorBound_firstDerivBound_spec
-- name    : TaylorBound.firstDerivBound_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:02:05.633037+00:00
-- url     : https://prove2.me/theorems/b3edb6d2-f8be-5b74-9e08-9c20b3d9471e
-- title:
--   Taylor Bound: first Deriv Bound spec
-- statement:
--   The Taylor Bound construction uses the first Deriv Bound spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L219-L221
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/TaylorBound.lean#L219-L221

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

theorem TaylorBound.firstDerivBound_spec {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (x : ℝ) :
    |deriv f x| ≤ firstDerivBound f hf := by sorry
