-- Prove2me | Theorems.hex_b7.hex_36.Thm_RademacherApprox_rademacherSum_variance_one
-- name    : RademacherApprox.rademacherSum_variance_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:09.370255+00:00
-- url     : https://prove2.me/theorems/b736ae45-623f-5429-8a5a-3e377cc13ed0
-- title:
--   Rademacher Approx: rademacher Sum variance one
-- statement:
--   **Variance of Rademacher Sum is One**
--   `Var(S_n) = n^{-1} * ∑_{j=1}^{n} Var(ε_j) = n^{-1} * n = 1`
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L220-L288
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/RademacherApprox.lean#L220-L288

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

theorem RademacherApprox.rademacherSum_variance_one (seq : IndepRademacherSeq Ω P) (n : ℕ) (hn : n ≠ 0) :
    ∫ ω, (rademacherSum seq.ε n ω) ^ 2 ∂(↑P) - (∫ ω, rademacherSum seq.ε n ω ∂(↑P)) ^ 2 = 1 := by sorry
