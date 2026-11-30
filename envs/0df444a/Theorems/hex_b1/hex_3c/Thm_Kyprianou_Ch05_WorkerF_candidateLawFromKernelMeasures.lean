-- Prove2me | Theorems.hex_b1.hex_3c.Thm_Kyprianou_Ch05_WorkerF_candidateLawFromKernelMeasures
-- name    : Kyprianou.Ch05.WorkerF.candidateLawFromKernelMeasures
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:39:06.433918+00:00
-- url     : https://prove2.me/theorems/b13c638d-0b4b-432f-b7a2-f396219312d9
-- title:
--   candidateLawFromKernelMeasures
-- statement:
--   Construct the limiting probability measure from the positive exponential and jump kernels. A signed correction proves the coefficient nonnegative; then the mixture has mass one, the required atom, tails, transform and positive-threshold convergence.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.candidateLawFromKernelMeasures
    (N : ℝ → FiniteMeasure ℝ) (E K : Measure ℝ)
    [IsProbabilityMeasure E] [IsFiniteMeasure K]
    (a m c r J : ℝ) (ha : 0 < a) (hm : 0 ≤ m) (hr : 0 ≤ r) (hJ : 0 ≤ J)
    (T k L : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hT : ∀ u, 0 ≤ u → 0 ≤ T u) (hk : ∀ b, 0 ≤ b → 0 ≤ k b)
    (hTlim : Tendsto T atTop (nhds 0))
    (hMass : m+c+r*J = 1)
    (hNs : ∀ x, (N x : Measure ℝ) (Iio 0) = 0)
    (hNm : ∀ x, (N x).mass = 1)
    (hEs : E (Iio 0) = 0) (hKs : K (Iio 0) = 0)
    (hEa : ∀ u, E {u} = 0) (hKa : ∀ u, K {u} = 0)
    (hKm : K univ = ENNReal.ofReal J)
    (hEt : ∀ u, 0 ≤ u → E (Ioi u) = ENNReal.ofReal (Real.exp (-a*u)))
    (hKt : ∀ u, 0 ≤ u → K (Ioi u) = ENNReal.ofReal (Real.exp (-a*u)*T u))
    (hEl : ∀ b, 0 ≤ b → (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂E) =
      ENNReal.ofReal (a/(a+b)))
    (hKl : ∀ b, 0 ≤ b → (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂K) = ENNReal.ofReal (k b))
    (hF : ∀ b, 0 ≤ b → ∀ᶠ x in atTop,
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(N x : Measure ℝ)) = ENNReal.ofReal (F b x))
    (hLim : ∀ b, 0 ≤ b → Tendsto (F b) atTop (nhds (L b)))
    (hL : ∀ b, 0 ≤ b → L b = m+c*(a/(a+b))+r*k b)
    (hLn : ∀ b, 0 ≤ b → 0 ≤ L b) :
    ∃ G : Measure ℝ, IsProbabilityMeasure G ∧ G (Iio 0) = 0 ∧
      G {0} = ENNReal.ofReal m ∧
      (∀ u, 0 ≤ u → (G (Ioi u)).toReal = Real.exp (-a*u)*(c+r*T u)) ∧
      (∀ b, 0 ≤ b → (∫ z in Ioi (0 : ℝ), Real.exp (-b*z) ∂G) = L b-m) ∧
      (∀ u, 0 < u → Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal)
        atTop (nhds ((G (Ioi u)).toReal))) := by
  sorry
