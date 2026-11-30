-- Prove2me | Theorems.hex_b0.hex_89.Thm_EfronSteinApp_CompactlySupportedSmooth_bounded
-- name    : EfronSteinApp.CompactlySupportedSmooth.bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:59:44.878618+00:00
-- url     : https://prove2.me/theorems/b0894af6-6054-5293-af6b-546d67f32776
-- title:
--   Compactly Supported Smooth: bounded
-- statement:
--   A compactly supported smooth function is bounded.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L64-L66
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L64-L66

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
variable {Ω : Type*}

theorem EfronSteinApp.CompactlySupportedSmooth.bounded {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by sorry
