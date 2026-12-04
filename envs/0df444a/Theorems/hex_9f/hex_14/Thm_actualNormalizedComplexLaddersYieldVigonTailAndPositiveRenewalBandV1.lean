-- Prove2me | Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
-- name    : actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:06:42.451792+00:00
-- url     : https://prove2.me/theorems/9f14e4d4-f0e3-5392-ac50-a0339a37bbc4
-- title:
--   Actual normalized dual ladder laws provide Vigon’s positive renewal input
-- statement:
--   On a complete probability space, suppose a non-compound-Poisson Lévy process has compatible admissible dual clocks and actual complex ladder exponents with the normalized characteristic product. Its actual ascending height has a killed triplet whose exponent is the ascending real height restriction. The projected actual descending renewal measure charges every positive band from zero, and the ascending height jump tail is the Lévy jump tail integrated against this projected measure.
-- source:
--   Kyprianou (2006), Theorem 7.8 and Exercise 7.4(i): actual Vigon inputs from normalized bivariate ladder laws.

import Theorems.hex_37.hex_f1.Thm_Kyprianou_Ch07_vigonAscendingLadderJumpTail
import Theorems.hex_a9.hex_0f.Thm_realRayLadderBernsteinTripletExistsForCompatibleClockV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_de.hex_b9.Thm_actualLadderRenewalMassPositiveOnEveryNearZeroBandV1
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
    {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (Lup Ldown : NNReal → Ω → NNReal)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hPi : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLU : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLD : IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) Ldown)
    (hC : ∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A)
    (hA : ∀ t : NNReal, Measurable[F t] (X t))
    (hI : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ ∀ i, X (s + times i) w - X s w ∈ A i} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (Ψ : ℝ → ℂ) (ku kd : ℂ → ℂ → ℂ)
    (hΨ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(θ * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * Ψ θ))
    (hKU : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          z * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*ku a z))
    (hKD : ∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          z * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kd a z))
    (hBoundary : ∀ θ : ℝ, ku 0 (-Complex.I*(θ:ℂ)) * kd 0 (Complex.I*(θ:ℂ)) = Ψ θ) :
    ∃ (η drift : ℝ) (PiH W : Measure ℝ) (φ : ℝ → ℝ),
      Kyprianou.Ch05.IsKilledLaplaceTriplet η drift PiH φ ∧
      (∀ q : ℝ, 0 ≤ q → ku 0 (q:ℂ) = (φ q:ℂ)) ∧
      (∀ B : Set ℝ, MeasurableSet B → W B =
        ∫⁻ r : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown r.toNNReal w
          t ≠ ⊤ ∧ runningMaximum (fun s z => -X s z) (t.untopD 0) w ∈ B} ∂volume) ∧
      (∀ y : ℝ, 0 < y → 0 < W (Icc 0 y)) ∧
      ∀ y : ℝ, 0 < y → PiH (Ioi y) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W := by
  sorry
