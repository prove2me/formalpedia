-- Prove2me | Theorems.hex_95.hex_99.Thm_EfronSteinApp_compactlySupported_smooth_integrable_sq
-- name    : EfronSteinApp.compactlySupported_smooth_integrable_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:21.169161+00:00
-- url     : https://prove2.me/theorems/95993943-0267-53df-a2af-f25516749c6a
-- title:
--   Efron Stein App: compactly Supported smooth integrable sq
-- statement:
--   **Part 1 Main Result**: For `f ∈ C_c²(ℝ)` and any random variable `X`,
--   the expectation `E[f(X)²]` is finite.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L100-L109
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L100-L109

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

theorem EfronSteinApp.compactlySupported_smooth_integrable_sq {f : ℝ → ℝ}
    (hf : CompactlySupportedSmooth f)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) :
    Integrable (fun ω => (f (X ω))^2) P := by sorry
