-- Prove2me | Theorems.hex_59.hex_5a.Thm_actualAscendingTimeTiltFiniteFromUnitTimeClockNormalizationV1
-- name    : actualAscendingTimeTiltFiniteFromUnitTimeClockNormalizationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:18:36.528478+00:00
-- url     : https://prove2.me/theorems/595a4436-1893-5098-a91a-f733b31eb69a
-- title:
--   The actual ascending time discount is finite under unit-time normalization
-- statement:
--   The exact reciprocal product of the two unit-time logarithms forces the ascending time Laplace exponent to be positive and hence its time-discounted renewal integral finite.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem actualAscendingTimeTiltFiniteFromUnitTimeClockNormalizationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (L K : NNReal → Ω → NNReal)
    (U V : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hY : IsRealLevyProcess P (fun t w => -X t w))
    (hLm : ∀ t, Measurable (L t)) (hKm : ∀ t, Measurable (K t))
    (hLmono : ∀ᵐ w ∂P, Monotone (fun r => L r w))
    (hKmono : ∀ᵐ w ∂P, Monotone (fun r => K r w))
    (hU : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume)
    (hV : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      V B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime K s.toNNReal w
        t ≠ ⊤ ∧ (t.untopD 0,runningMaximum (fun t w => -X t w) (t.untopD 0) w) ∈ B} ∂volume)
    (κ kHat : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp
          (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ a b))
    (hkHat : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime K r w
        if t = ⊤ then 0 else Complex.exp
          (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum (fun t w => -X t w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kHat a b))
    (hNorm : Real.log (∫ w, let t := inverseLocalTime L 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime K 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0:NNReal):ℝ)) ∂P) = 1) :
    (∫⁻ z : NNReal × ℝ, ENNReal.ofReal (Real.exp (-(z.1:ℝ))) ∂U) < ⊤ := by sorry
