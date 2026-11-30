-- Prove2me | Theorems.hex_67.hex_d4.Thm_RademacherApprox_IsRademacher_second_moment
-- name    : RademacherApprox.IsRademacher.second_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:59.761264+00:00
-- url     : https://prove2.me/theorems/67d4f34f-1e40-5d24-8f8e-611cc82ef4cb
-- title:
--   Is Rademacher: second moment
-- statement:
--   The second moment of a Rademacher random variable is 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L132-L137
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L132-L137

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

theorem RademacherApprox.IsRademacher.second_moment {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : Ω → ℝ} (hε : Measurable ε) (h : IsRademacher P ε) : ∫ x, (ε x) ^ 2 ∂P = 1 := by sorry
