-- Prove2me | Theorems.hex_9c.hex_0c.Thm_EfronSteinApp_integrable_sq_of_bounded
-- name    : EfronSteinApp.integrable_sq_of_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:03.731458+00:00
-- url     : https://prove2.me/theorems/9c0c5331-410e-52ae-b220-23df179a1f22
-- title:
--   Efron Stein App: integrable sq of bounded
-- statement:
--   A bounded function is square-integrable on any finite measure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L83-L96
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L83-L96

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
variable [MeasurableSpace Ω]

theorem EfronSteinApp.integrable_sq_of_bounded {P : Measure Ω} [IsFiniteMeasure P]
    {g : Ω → ℝ} (hg : AEStronglyMeasurable g P) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ᵐ ω ∂P, ‖g ω‖ ≤ C) :
    Integrable (fun ω => (g ω)^2) P := by sorry
