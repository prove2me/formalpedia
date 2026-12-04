-- Prove2me | Theorems.hex_8b.hex_8b.Thm_bivariateLaplaceSubprobabilitySemigroupExponentV1
-- name    : bivariateLaplaceSubprobabilitySemigroupExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T13:58:41.143719+00:00
-- url     : https://prove2.me/theorems/8b8bc727-9a88-5403-aacb-e388cf66f3f0
-- title:
--   Full complex exponent of a bivariate subprobability semigroup
-- statement:
--   A stochastically continuous bivariate Laplace transform semigroup of subprobability laws on the nonnegative quadrant, started at the point mass at the origin, has an exponential representation on the entire product of closed right half-planes. The exponent is jointly continuous there and holomorphic in the second parameter on its open right half-plane.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
open Set Filter MeasureTheory
open scoped Topology NNReal Interval ENNReal
set_option autoImplicit false

theorem bivariateLaplaceSubprobabilitySemigroupExponentV1
    (μ : ℝ → Measure (NNReal × NNReal))
    (hF : ∀ t, IsFiniteMeasure (μ t))
    (hMass : ∀ t, μ t univ ≤ 1)
    (hZero : μ 0 = Measure.dirac (0,0))
    (G : (ℂ × ℂ) → ℝ → ℂ)
    (hG : ∀ p t, G p t = ∫ y, Complex.exp
      (-(p.1 * (↑(y.1:ℝ):ℂ) + p.2 * (↑(y.2:ℝ):ℂ))) ∂μ t)
    (hTime : ∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re → Continuous (G p))
    (hSem : ∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re →
      ∀ s t, 0 ≤ s → 0 ≤ t → G p (s+t) = G p s * G p t) :
    ∃ k : ℂ → ℂ → ℂ,
      (∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re →
        ∀ t, 0 ≤ t → G p t = Complex.exp (-(↑t:ℂ) * k p.1 p.2)) ∧
      ContinuousOn (fun p : ℂ × ℂ => k p.1 p.2)
        {p : ℂ × ℂ | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      ∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (k a) {b : ℂ | 0 < b.re} := by sorry
