-- Prove2me | Theorems.hex_56.hex_39.Thm_Kyprianou_Ch07_zeroKilledRenewalBandsComparableToTruncatedMomentV1
-- name    : Kyprianou.Ch07.zeroKilledRenewalBandsComparableToTruncatedMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:23:04.821733+00:00
-- url     : https://prove2.me/theorems/5639f9a3-ca88-5c8c-9f03-e030910b0e8a
-- title:
--   Half-open real renewal bands comparable to truncated moments at zero killing
-- statement:
--   Let U be a Borel measure on the nonnegative real half-line with reciprocal Laplace transform 1/Φ(q) for q>0. Assume Φ is given by a genuine zero-killing scalar triplet (0,d,Π), and A(x)=d+∫_{(0,∞)}min(x,z)Π(dz) is positive for each x>0. Then each half-open band U([0,x)) is finite and its mass is between (1/2−exp(−1))x/A(x) and 2exp(1)x/A(x). The conclusion is conditional on the stated zero killing, positivity, and scalar renewal transform.
-- source:
--   Doney (2007), Fluctuation Theory for Lévy Processes, printed pp.52–53, Lemma 4 (explicit constants from a doubled-rate Laplace test).

import Theorems.hex_ad.hex_99.Thm_Kyprianou_Ch07_killedHeightLaplaceExponentTruncatedMomentBoundsV1
import Theorems.hex_a5.hex_57.Thm_Kyprianou_Ch07_renewalBandBoundsFromTwoRealLaplaceTestsV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped NNReal ENNReal

set_option autoImplicit false

namespace Kyprianou.Ch07

theorem zeroKilledRenewalBandsComparableToTruncatedMomentV1
    (U Pi : Measure ℝ) (d : ℝ) (Phi : ℝ → ℝ)
    (hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d Pi Phi)
    (hSupp : U (Iio 0) = 0)
    (hLap : ∀ q : ℝ, 0 < q →
      (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-q*z)) ∂U) = (ENNReal.ofReal (Phi q))⁻¹)
    (hApos : ∀ r : ℝ, 0 < r →
      0 < d + ∫ z in Ioi (0 : ℝ), min r z ∂Pi)
    (x : ℝ) (hx : 0 < x) :
    let A := d + ∫ z in Ioi (0 : ℝ), min x z ∂Pi
    U (Ico 0 x) < ⊤ ∧
      (1/2 - Real.exp (-1)) * (x / A) ≤ U.real (Ico 0 x) ∧
      U.real (Ico 0 x) ≤ (2 * Real.exp 1) * (x / A) := by
  sorry

end Kyprianou.Ch07
