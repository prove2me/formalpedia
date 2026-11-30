-- Prove2me | Theorems.hex_cc.hex_5f.Thm_RademacherApprox_IndepRademacherSeq_integrable_mul
-- name    : RademacherApprox.IndepRademacherSeq.integrable_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:59:03.375485+00:00
-- url     : https://prove2.me/theorems/cc5f046a-2043-5afb-a69b-7f0b82e262ee
-- title:
--   Indep Rademacher Seq: integrable mul
-- statement:
--   The product of two Rademacher random variables is integrable.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L198-L200
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L198-L200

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

theorem RademacherApprox.IndepRademacherSeq.integrable_mul (seq : IndepRademacherSeq Ω P) (i j : ℕ) :
    Integrable (fun ω => seq.ε i ω * seq.ε j ω) (↑P) := by sorry
