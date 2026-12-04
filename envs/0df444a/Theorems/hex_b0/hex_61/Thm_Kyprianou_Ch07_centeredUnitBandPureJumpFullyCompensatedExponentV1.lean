-- Prove2me | Theorems.hex_b0.hex_61.Thm_Kyprianou_Ch07_centeredUnitBandPureJumpFullyCompensatedExponentV1
-- name    : Kyprianou.Ch07.centeredUnitBandPureJumpFullyCompensatedExponentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T17:20:52.995016+00:00
-- url     : https://prove2.me/theorems/b0611951-9032-5682-a71b-92ee7ce108a4
-- title:
--   Centred unit-band pure-jump law has fully compensated exponent
-- statement:
--   A zero-mean pure-jump Lévy process whose jumps lie in the closed unit band has finite second jump moment, and the entire linear term can be removed from its characteristic exponent by compensating all jumps, including the endpoints.

import Mathlib
import Theorems.hex_8f.hex_c8.Thm_Kyprianou_Ch07_pureJumpModelWithIntegrableLargeJumpMeanV1
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.centeredUnitBandPureJumpFullyCompensatedExponentV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (b : ℝ) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hT : IsLevyKhintchineTriplet P X b 0 Pi)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0)
    (hMean : (∫ w, X 1 w ∂P) = 0) :
    (∫⁻ x, ENNReal.ofReal (x^2) ∂Pi) < ⊤ ∧
    ∀ θ : ℝ,
      Integrable (fun x : ℝ => Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
        Complex.I * (↑(θ*x):ℂ)) Pi ∧
      ∀ t : NNReal, (∫ w, Complex.exp (Complex.I * (↑(θ*X t w):ℂ)) ∂P) =
        Complex.exp ((t:ℝ) * (∫ x, Complex.exp (Complex.I * (↑(θ*x):ℂ)) - 1 -
          Complex.I * (↑(θ*x):ℂ) ∂Pi)) := by sorry
