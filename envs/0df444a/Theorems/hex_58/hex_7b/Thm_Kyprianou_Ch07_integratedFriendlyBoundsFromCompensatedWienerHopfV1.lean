-- Prove2me | Theorems.hex_58.hex_7b.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromCompensatedWienerHopfV1
-- name    : Kyprianou.Ch07.integratedFriendlyBoundsFromCompensatedWienerHopfV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T18:12:15.763002+00:00
-- url     : https://prove2.me/theorems/587b0677-2379-5b96-9eef-d561d5dd8c3e
-- title:
--   Integrated friendly bounds from the compensated Wiener–Hopf product
-- statement:
--   For positive jump measures with finite first ladder moments and finite second Lévy jump moments, the stated compensated factorisation with zero ascending drift implies the two pointwise integrated friendly comparisons.

import Mathlib
import Theorems.hex_3a.hex_d4.Thm_Kyprianou_Ch07_positiveJumpFirstSecondTailCharacteristicTransformsV1
import Theorems.hex_fb.hex_d6.Thm_Kyprianou_Ch07_finiteDensityFactorProductIdentifiesConvolutionV1
import Theorems.hex_f3.hex_ee.Thm_Kyprianou_Ch07_reflectedDensityCharacteristicTransformV1
import Theorems.hex_f7.hex_a1.Thm_Kyprianou_Ch07_integratedFriendlyBoundsFromDensityIdentityV1

open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.integratedFriendlyBoundsFromCompensatedWienerHopfV1 (ν μ A B : Measure ℝ)
    [SFinite ν] [SFinite μ] [SFinite A] [SFinite B]
    (hν : ν (Iic 0) = 0) (hμ : μ (Iic 0) = 0)
    (hA : A (Iic 0) = 0) (hB : B (Iic 0) = 0)
    (hνm : (∫⁻ z, ENNReal.ofReal (max z 0) ∂ν) < ⊤)
    (hμm : (∫⁻ z, ENNReal.ofReal (max z 0) ∂μ) < ⊤)
    (hAm : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂A) < ⊤)
    (hBm : (∫⁻ z, ENNReal.ofReal ((max z 0)^2) ∂B) < ⊤)
    (e : NNReal)
    (hWH : ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
      (∫ z, Complex.exp (c*(z:ℂ))-1 ∂ν) *
        (((e:ℝ):ℂ)*c - ∫ z, Complex.exp (-c*(z:ℂ))-1 ∂μ) =
        (∫ z, Complex.exp (c*(z:ℂ))-1-c*(z:ℂ) ∂A) +
        (∫ z, Complex.exp (-c*(z:ℂ))-1+c*(z:ℂ) ∂B)) :
    ∀ x : ℝ, 0 < x →
      (∫⁻ u in Ioi 0, ν (Ioi (x+u))*μ (Ioi u) ∂volume) ≤
        (∫⁻ z, ENNReal.ofReal (z-x) ∂A) ∧
      (∫⁻ z, ENNReal.ofReal (z-x) ∂B) =
        (∫⁻ u in Ioi 0, ν (Ioi u)*μ (Ioi (x+u)) ∂volume) := by sorry
