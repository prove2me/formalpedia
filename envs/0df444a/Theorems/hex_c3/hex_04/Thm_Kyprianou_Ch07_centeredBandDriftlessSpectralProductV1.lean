-- Prove2me | Theorems.hex_c3.hex_04.Thm_Kyprianou_Ch07_centeredBandDriftlessSpectralProductV1
-- name    : Kyprianou.Ch07.centeredBandDriftlessSpectralProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T09:13:33.35808+00:00
-- url     : https://prove2.me/theorems/c3046e53-bdd0-57fa-a4bd-c3082251da68
-- title:
--   Normalised driftless spectral product for a centred bounded-jump Lévy process
-- statement:
--   For a centred pure-jump Lévy process of unbounded variation whose jumps are supported on the unit band and which does not creep upwards, the actual dual ladder heights have finite first moments. The ascending ladder drift is zero. Their normalised Fourier factors multiply to the negative fully compensated Lévy exponent.
-- source:
--   Doney (2007), Fluctuation Theory for Lévy Processes, §6.4, Theorem 20; integrated friendly-identity argument.

import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open Kyprianou.Ch05 Kyprianou.Ch06
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.centeredBandDriftlessSpectralProductV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b 0 Pi)
    (hUV : ¬ (∫⁻ z in {z : ℝ | |z| < 1}, ENNReal.ofReal |z| ∂Pi) < ⊤)
    (hSupp : Pi (Icc (-1) 1)ᶜ = 0)
    (hInt : Integrable (X 1) P) (hMean : (∫ w, X 1 w ∂P) = 0)
    (hNo : ¬ 0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) :
    ∃ (ν μ : Measure ℝ) (e : NNReal),
      ν (Iic 0) = 0 ∧ μ (Iic 0) = 0 ∧
      (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal z ∂ν) < ⊤ ∧
      (∫⁻ z in Ioi (0:ℝ), ENNReal.ofReal z ∂μ) < ⊤ ∧
      (∫⁻ z, ENNReal.ofReal (z^2) ∂Pi) < ⊤ ∧
      ∀ θ : ℝ, let c := (θ:ℂ)*Complex.I
        Integrable (fun z : ℝ => Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)) Pi ∧
        (∫ z in Ioi (0:ℝ), (1-Complex.exp (c*(z:ℂ))) ∂ν) *
          (((e:ℝ):ℂ)*c + ∫ z in Ioi (0:ℝ), (1-Complex.exp (-c*(z:ℂ))) ∂μ) =
          -(∫ z, (Complex.exp (c*(z:ℂ))-1-c*(z:ℂ)) ∂Pi) := by sorry
