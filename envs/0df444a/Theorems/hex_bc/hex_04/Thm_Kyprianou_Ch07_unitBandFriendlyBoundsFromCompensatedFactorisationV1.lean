-- Prove2me | Theorems.hex_bc.hex_04.Thm_Kyprianou_Ch07_unitBandFriendlyBoundsFromCompensatedFactorisationV1
-- name    : Kyprianou.Ch07.unitBandFriendlyBoundsFromCompensatedFactorisationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T18:12:12.34567+00:00
-- url     : https://prove2.me/theorems/bc04e8f1-2798-5e66-b2a8-312f34fbd3cf
-- title:
--   Unit-band friendly bounds by restricting and reflecting the jump measures
-- statement:
--   Given the compensated factorisation and the integrated friendly comparison for positive measures, restrict to the positive and reflected negative jump measures to obtain the precise unit-band friendly bounds.

import Mathlib
import Theorems.hex_9d.hex_1e.Thm_AvramDividend_Classical_gaussian_levy_positive_restrict_sigmaFinite
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.unitBandFriendlyBoundsFromCompensatedFactorisationV1 (Pi ν μ : Measure ℝ) (e : NNReal)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0)
    (hZero : Pi {0} = 0)
    (hSq : (∫⁻ z, ENNReal.ofReal (z^2) ∂Pi) < ⊤)
    (hνm : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂ν) < ⊤)
    (hμm : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂μ) < ⊤)
    (hInt : ∀ θ : ℝ, Integrable
      (fun z : ℝ => Complex.exp (((θ:ℂ)*Complex.I)*(z:ℂ))-1-((θ:ℂ)*Complex.I)*(z:ℂ)) Pi)
    (hWH : ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z in Ioi 0, Complex.exp (c*(z:ℂ))-1 ∂ν) *
        (((e:ℝ):ℂ)*c - ∫ z in Ioi 0, Complex.exp (-c*(z:ℂ))-1 ∂μ) =
        ∫ z, Complex.exp (c*(z:ℂ))-1-c*(z:ℂ) ∂Pi)
    (hFriendly : ∀ (V W A B : Measure ℝ)
      [SFinite V] [SFinite W] [SFinite A] [SFinite B],
      V (Iic 0) = 0 → W (Iic 0) = 0 → A (Iic 0) = 0 → B (Iic 0) = 0 →
      (∫⁻ z, ENNReal.ofReal (max z 0) ∂V) < ⊤ →
      (∫⁻ z, ENNReal.ofReal (max z 0) ∂W) < ⊤ →
      (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂A) < ⊤ →
      (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B) < ⊤ →
      ∀ (a : NNReal),
      (∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z, Complex.exp (c*(z:ℂ))-1 ∂V) *
        (((a:ℝ):ℂ)*c - ∫ z, Complex.exp (-c*(z:ℂ))-1 ∂W) =
        (∫ z, Complex.exp (c*(z:ℂ))-1-c*(z:ℂ) ∂A) +
        (∫ z, Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ) ∂B)) →
      ∀ x : ℝ, 0 < x →
        (∫⁻ u in Ioi 0, V (Ioi (x+u))*W (Ioi u) ∂volume) ≤
          (∫⁻ z, ENNReal.ofReal (z-x) ∂A) ∧
        (∫⁻ z, ENNReal.ofReal (z-x) ∂B) =
          (∫⁻ u in Ioi 0, V (Ioi u)*W (Ioi (x+u)) ∂volume)) :
    ∀ x : ℝ, 0 < x →
        (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
          (∫⁻ t in Ioc 0 1, ENNReal.ofReal t ∂Pi) ∧
        (∫⁻ z in Ioo (-1) 0, ENNReal.ofReal (-z-x) ∂Pi) ≤
          (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by sorry
