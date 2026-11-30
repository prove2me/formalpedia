-- Prove2me | Theorems.hex_5c.hex_7f.Thm_RademacherApprox_rademacherSum_expectation_zero
-- name    : RademacherApprox.rademacherSum_expectation_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:59:05.814881+00:00
-- url     : https://prove2.me/theorems/5c7f821a-ef0c-54a8-a190-3a2880f7a4f5
-- title:
--   Rademacher Approx: rademacher Sum expectation zero
-- statement:
--   **Expectation of Rademacher Sum is Zero**
--   `E[S_n] = n^{-1/2} * ∑_{j=1}^{n} E[ε_j] = 0`
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L204-L216
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L204-L216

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

theorem RademacherApprox.rademacherSum_expectation_zero (seq : IndepRademacherSeq Ω P) (n : ℕ) :
    ∫ ω, rademacherSum seq.ε n ω ∂(↑P) = 0 := by sorry
