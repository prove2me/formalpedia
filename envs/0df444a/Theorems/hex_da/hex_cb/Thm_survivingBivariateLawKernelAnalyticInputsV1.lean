-- Prove2me | Theorems.hex_da.hex_cb.Thm_survivingBivariateLawKernelAnalyticInputsV1
-- name    : survivingBivariateLawKernelAnalyticInputsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:04:26.935219+00:00
-- url     : https://prove2.me/theorems/dacb7602-38c1-5043-862f-f00e716f3f57
-- title:
--   Analytic inputs from a surviving bivariate convolution law
-- statement:
--   For a bivariate process starting at zero and right-continuous there, with a lifetime positive near zero, the surviving laws are subprobability measures. If those laws convolve across nonnegative times, their complex Laplace transforms form semigroups and extend continuously in time on the closed complex right half-planes.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.NNReal.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Group
open Set Filter MeasureTheory
open scoped Topology NNReal Interval ENNReal
set_option autoImplicit false

theorem survivingBivariateLawKernelAnalyticInputsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → NNReal × NNReal) (S : ℝ → Set Ω)
    (hY : ∀ t, Measurable (Y t)) (hS : ∀ t, MeasurableSet (S t))
    (hz : ∀ᵐ ω ∂P, Y 0 ω = (0,0) ∧ ω ∈ S 0 ∧
      ContinuousWithinAt (fun t => Y t ω) (Ici 0) 0 ∧
      ∀ᶠ t in 𝓝[Ici (0:ℝ)] 0, ω ∈ S t)
    (hConv : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      Measure.map (Y (s+t)) (P.restrict (S (s+t))) =
        Measure.map (fun z : (NNReal × NNReal) × (NNReal × NNReal) => z.1 + z.2)
          ((Measure.map (Y s) (P.restrict (S s))).prod
            (Measure.map (Y t) (P.restrict (S t))))) :
    let μ (t : ℝ) := Measure.map (Y (max t 0)) (P.restrict (S (max t 0)))
    let G (p : ℂ × ℂ) (t : ℝ) := ∫ y,
      Complex.exp (-(p.1 * (↑(y.1:ℝ):ℂ) + p.2 * (↑(y.2:ℝ):ℂ))) ∂μ t
    (∀ t, IsFiniteMeasure (μ t)) ∧ (∀ t, μ t univ ≤ 1) ∧
      μ 0 = Measure.dirac (0,0) ∧
      (∀ p : ℂ × ℂ, 0 ≤ p.1.re → 0 ≤ p.2.re → Continuous (G p)) ∧
      (∀ p : ℂ × ℂ, ∀ s t, 0 ≤ s → 0 ≤ t → G p (s+t) = G p s * G p t) ∧
      (∀ p : ℂ × ℂ, ∀ t, 0 ≤ t →
        G p t = ∫ ω, (S t).indicator (fun ω => Complex.exp
          (-(p.1 * (↑((Y t ω).1:ℝ):ℂ) + p.2 * (↑((Y t ω).2:ℝ):ℂ)))) ω ∂P) := by sorry
