-- Prove2me | Theorems.hex_4d.hex_98.Thm_Kyprianou_Ch07_unitBoundedInverseVigonDriftMomentComparisonV1
-- name    : Kyprianou.Ch07.unitBoundedInverseVigonDriftMomentComparisonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:49:15.257049+00:00
-- url     : https://prove2.me/theorems/4d989dfc-7979-570a-a9e9-f7c67a092d73
-- title:
--   Unit-bounded inverse Vigon comparison retaining the ladder drift
-- statement:
--   For a positive unit-bounded jump tail and two unkilled height triplets, the inverse Vigon law and reciprocal renewal transform imply upper and lower bounds for the truncated ascending height moment including its drift. The comparison integrals use only the positive unit band.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_74.hex_10.Thm_Kyprianou_Ch07_inverseVigonTruncatedHeightMomentBandComparisonV1
import Theorems.hex_9d.hex_1e.Thm_AvramDividend_Classical_gaussian_levy_positive_restrict_sigmaFinite
import Theorems.hex_56.hex_39.Thm_Kyprianou_Ch07_zeroKilledRenewalBandsComparableToTruncatedMomentV1
import Theorems.hex_ad.hex_99.Thm_Kyprianou_Ch07_killedHeightLaplaceExponentTruncatedMomentBoundsV1
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.unitBoundedInverseVigonDriftMomentComparisonV1 (Pi PiH μ U : Measure ℝ) [SFinite Pi]
    (d e : ℝ) (φ χ : ℝ → ℝ)
    (hT : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d PiH φ)
    (hTD : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 e μ χ)
    (hMom : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂PiH) < ⊤)
    (hMomD : (∫⁻ z in Ioi 0, ENNReal.ofReal z ∂μ) < ⊤)
    (hPos : ∀ q : ℝ, 0 < q → 0 < χ q)
    (hUS : U (Iio 0) = 0)
    (hLap : ∀ q : ℝ, 0 < q → (∫⁻ z, ENNReal.ofReal (Real.exp (-q*z)) ∂U) =
      (ENNReal.ofReal (χ q))⁻¹)
    (hS : Pi (Ioi 1) = 0)
    (hV : ∀ u : ℝ, 0 < u →
      PiH (Ioi u) = ∫⁻ z in Ici 0, Pi (Ioi (u+z)) ∂U) :
    let A (x : ℝ) := d + ∫ z in Ioi 0, min (max x 0) z ∂PiH
    let B (x : ℝ) := e + ∫ z in Ioi 0, min (max x 0) z ∂μ
    ∀ x : ℝ, 0 ≤ x →
      let J := ∫⁻ t in Ioc 0 1, ENNReal.ofReal (t*min x t/B t) ∂Pi
      ENNReal.ofReal d + ENNReal.ofReal ((1/2-Real.exp (-1))/4)*J ≤ ENNReal.ofReal (A x) ∧
      ENNReal.ofReal (A x) ≤ ENNReal.ofReal d + ENNReal.ofReal (2*Real.exp 1)*J := by sorry
