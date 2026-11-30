-- Prove2me | Theorems.hex_b4.hex_83.Thm_EfronSteinApp_compactlySupported_continuous_bounded
-- name    : EfronSteinApp.compactlySupported_continuous_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:13.796391+00:00
-- url     : https://prove2.me/theorems/b4830aa5-230a-5385-91ab-b5df0fabaf23
-- title:
--   Efron Stein App: compactly Supported continuous bounded
-- statement:
--   A continuous compactly supported function is bounded.
--   This follows from the Extreme Value Theorem: continuous functions on compact sets attain
--   their maximum.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L58-L61
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L58-L61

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

theorem EfronSteinApp.compactlySupported_continuous_bounded {f : ℝ → ℝ}
    (hcont : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C := by sorry
