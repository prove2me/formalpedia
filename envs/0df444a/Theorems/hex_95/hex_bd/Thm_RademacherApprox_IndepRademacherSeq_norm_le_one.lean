-- Prove2me | Theorems.hex_95.hex_bd.Thm_RademacherApprox_IndepRademacherSeq_norm_le_one
-- name    : RademacherApprox.IndepRademacherSeq.norm_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:59:02.438771+00:00
-- url     : https://prove2.me/theorems/95bd099c-f3a0-57e6-a759-825a03be3229
-- title:
--   Indep Rademacher Seq: norm le one
-- statement:
--   Rademacher random variables are bounded by 1 almost everywhere.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L178-L195
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L178-L195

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
variable (Ω : Type*) [MeasurableSpace Ω]
variable {Ω}
variable {P : ProbabilityMeasure Ω}

theorem RademacherApprox.IndepRademacherSeq.norm_le_one (seq : IndepRademacherSeq Ω P) (i : ℕ) :
    ∀ᵐ ω ∂(↑P : Measure Ω), ‖seq.ε i ω‖ ≤ 1 := by sorry
