-- Prove2me | Theorems.hex_8a.hex_85.Thm_RademacherApprox_rademacher_expectation_zero
-- name    : RademacherApprox.rademacher_expectation_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:29.332133+00:00
-- url     : https://prove2.me/theorems/8a8592cd-0703-569a-97a2-6f3c15d5ed0b
-- title:
--   Rademacher Approx: rademacher expectation zero
-- statement:
--   The expectation of a Rademacher random variable is 0.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L84-L95
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L84-L95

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

theorem RademacherApprox.rademacher_expectation_zero : ∫ x, x ∂rademacherMeasure = 0 := by sorry
