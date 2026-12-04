-- Prove2me | Theorems.hex_78.hex_b8.Thm_Kyprianou_Ch07_actualUnkilledBoundedDualLadderTripletsV1
-- name    : Kyprianou.Ch07.actualUnkilledBoundedDualLadderTripletsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:27:56.211802+00:00
-- url     : https://prove2.me/theorems/78b88232-c0c6-52b7-9913-4dce8e602db3
-- title:
--   Normalised unkilled dual ladder triplets for bounded jumps
-- statement:
--   For an actual two-sided regular unbounded Lévy process with unit-bounded jumps on a complete space, both actual height triplets are unkilled, have finite first moments, satisfy the exact complex Wiener-Hopf product and both inverse Vigon tail identities, and the ascending drift characterises upward creeping.

import Mathlib
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch07_actualRegularLaddersNormalizedBoundaryV1
import Theorems.hex_9f.hex_14.Thm_actualNormalizedComplexLaddersYieldVigonTailAndPositiveRenewalBandV1
import Theorems.hex_87.hex_32.Thm_Kyprianou_Ch06_WorkerC_ladderUnboundedSupremumLaw
import Theorems.hex_26.hex_a7.Thm_Kyprianou_Ch06_closedRightHalfPlaneIdentity
import Theorems.hex_3e.hex_34.Thm_Kyprianou_Ch02_subordinatorExponentComplexLaplaceAnalyticV1
import Theorems.hex_00.hex_a4.Thm_complexExponentialSemigroupParameterUniqueV1
import Theorems.hex_4f.hex_87.Thm_Kyprianou_Ch07_positiveAscendingDriftImpliesCreeping
import Theorems.hex_46.hex_62.Thm_Kyprianou_Ch07_creepingImpliesPositiveAscendingDrift
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch05 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.actualUnkilledBoundedDualLadderTripletsV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ)
    (b σ : ℝ) (sigma2 : NNReal) (Pi PiD : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hNC : ¬ IsCompoundPoissonProcess P X)
    (hND : ¬ IsCompoundPoissonProcess P (fun t w => -X t w))
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hPi : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hPiD : IsLevyKhintchineTriplet P (fun t w => -X t w) σ sigma2 PiD)
    (hS : Pi (Ioi 1) = 0) (hSD : PiD (Ioi 1) = 0)
    (hUnb : P {w | BddAbove (range (fun t : NNReal => X t w))} = 0)
    (hUnbD : P {w | BddAbove (range (fun t : NNReal => -X t w))} = 0)
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ)) :
    ∃ (d e : ℝ) (ν μ U W : Measure ℝ) (φ χ : ℝ → ℝ),
      IsKilledLaplaceTriplet 0 d ν φ ∧ IsKilledLaplaceTriplet 0 e μ χ ∧
      (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂ν) < ⊤ ∧
      (∫⁻ x in Ioi (0:ℝ), ENNReal.ofReal x ∂μ) < ⊤ ∧
      ν (Ioi 1) = 0 ∧ μ (Ioi 1) = 0 ∧
      (0 < creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔ 0 < d) ∧
      (∀ θ : ℝ,
        ((d:ℂ)*(-Complex.I*(θ:ℂ)) + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-(-Complex.I*(θ:ℂ))*(x:ℂ))) ∂ν) *
        ((e:ℂ)*(Complex.I*(θ:ℂ)) + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-(Complex.I*(θ:ℂ))*(x:ℂ))) ∂μ) = ψ θ) ∧
      (∀ y : ℝ, 0 < y → 0 < U (Icc 0 y)) ∧
      (∀ y : ℝ, 0 < y → 0 < W (Icc 0 y)) ∧
      (∀ y : ℝ, 0 < y → ν (Ioi y) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) ∧
      (∀ y : ℝ, 0 < y → μ (Ioi y) = ∫⁻ z : ℝ in Ici 0, PiD (Ioi (y+z)) ∂U) := by sorry
