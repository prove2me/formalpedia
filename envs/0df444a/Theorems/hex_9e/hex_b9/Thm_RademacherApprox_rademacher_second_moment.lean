-- Prove2me | Theorems.hex_9e.hex_b9.Thm_RademacherApprox_rademacher_second_moment
-- name    : RademacherApprox.rademacher_second_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:58:31.091579+00:00
-- url     : https://prove2.me/theorems/9eb96e41-7680-56f3-9c76-764d299d3f0f
-- title:
--   Rademacher Approx: rademacher second moment
-- statement:
--   The second moment of a Rademacher random variable is 1.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L98-L109
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L98-L109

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

theorem RademacherApprox.rademacher_second_moment : ∫ x, x^2 ∂rademacherMeasure = 1 := by sorry
