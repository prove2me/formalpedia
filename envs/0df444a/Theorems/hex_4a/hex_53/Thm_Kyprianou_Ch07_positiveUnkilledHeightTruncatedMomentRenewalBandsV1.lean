-- Prove2me | Theorems.hex_4a.hex_53.Thm_Kyprianou_Ch07_positiveUnkilledHeightTruncatedMomentRenewalBandsV1
-- name    : Kyprianou.Ch07.positiveUnkilledHeightTruncatedMomentRenewalBandsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:48:59.935941+00:00
-- url     : https://prove2.me/theorems/4a534f29-c677-5a14-a8b7-c0e6b82153dc
-- title:
--   Positive unkilled height exponent yields monotone truncated moments and finite renewal bands
-- statement:
--   For an unkilled height subordinator with positive Laplace exponent and finite first jump moment, the truncated drift-plus-jump moment is monotone and positive, and the reciprocal Laplace renewal measure is sigma-finite with universal two-sided band bounds.

import Mathlib
import Theorems.hex_56.hex_39.Thm_Kyprianou_Ch07_zeroKilledRenewalBandsComparableToTruncatedMomentV1
import Theorems.hex_ad.hex_99.Thm_Kyprianou_Ch07_killedHeightLaplaceExponentTruncatedMomentBoundsV1
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.positiveUnkilledHeightTruncatedMomentRenewalBandsV1 (U ν : Measure ℝ) (d : ℝ) (φ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d ν φ)
    (hMom : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂ν) < ⊤)
    (hPos : ∀ q : ℝ, 0 < q → 0 < φ q)
    (hUS : U (Iio 0) = 0)
    (hLap : ∀ q : ℝ, 0 < q → (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂U) =
      (ENNReal.ofReal (φ q))⁻¹) :
    let A (r : ℝ) := d + ∫ z in Ioi 0, min (max r 0) z ∂ν
    Monotone A ∧ (∀ r : ℝ, 0 ≤ r → d ≤ A r) ∧
    (∀ r : ℝ, 0 < r → 0 < A r) ∧
    (∀ r : ℝ, U (Ico 0 r) < ⊤) ∧
    SigmaFinite U ∧
    (∀ r : ℝ, 0 < r →
      (1/2-Real.exp (-1))*r/A r ≤ U.real (Ico 0 r) ∧
      U.real (Ico 0 r) ≤ (2*Real.exp 1)*r/A r) ∧
    (∀ r : ℝ, 0 ≤ r →
      ENNReal.ofReal (A r) = ENNReal.ofReal d +
        ∫⁻ z in Ioi 0, ENNReal.ofReal (min r z) ∂ν) := by sorry
