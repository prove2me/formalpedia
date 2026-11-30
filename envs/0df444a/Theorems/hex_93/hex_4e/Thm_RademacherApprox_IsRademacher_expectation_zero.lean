-- Prove2me | Theorems.hex_93.hex_4e.Thm_RademacherApprox_IsRademacher_expectation_zero
-- name    : RademacherApprox.IsRademacher.expectation_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:25.487177+00:00
-- url     : https://prove2.me/theorems/934e444a-35af-5016-a791-528972437123
-- title:
--   Is Rademacher: expectation zero
-- statement:
--   The expectation of a Rademacher random variable is 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L125-L129
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L125-L129

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox
variable {Ω : Type*} [MeasurableSpace Ω]

theorem RademacherApprox.IsRademacher.expectation_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → ℝ} (hε : Measurable ε) (h : IsRademacher P ε) : ∫ x, ε x ∂P = 0 := by sorry
