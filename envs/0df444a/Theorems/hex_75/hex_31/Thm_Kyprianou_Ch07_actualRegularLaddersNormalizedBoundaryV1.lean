-- Prove2me | Theorems.hex_75.hex_31.Thm_Kyprianou_Ch07_actualRegularLaddersNormalizedBoundaryV1
-- name    : Kyprianou.Ch07.actualRegularLaddersNormalizedBoundaryV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T16:07:09.700428+00:00
-- url     : https://prove2.me/theorems/753164c9-1769-57fb-8f9c-50e9dbd9be11
-- title:
--   Exactly normalised actual regular Wiener–Hopf ladders
-- statement:
--   For a noncompound Lévy process regular on both sides on a complete probability space, choose simultaneous admissible local times on its completed natural filtration and their actual complex bivariate exponents so that the product of the zero-time boundary factors equals the characteristic exponent exactly. The compatible filtration conditions and continuity and holomorphy of both exponents hold.

import Mathlib
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_bb.hex_78.Thm_completedNaturalFiltrationFutureRectanglesV1
import Theorems.hex_31.hex_9c.Thm_Kyprianou_Ch03_completedNaturalCoordinateAdaptedV1
import Theorems.hex_1b.hex_8b.Thm_actualLadderExponentTransportUnderClockScaleV1
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.actualRegularLaddersNormalizedBoundaryV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (ψ : ℝ → ℂ)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hU : IsRegularFor P X 0 (Ici 0))
    (hD : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
    (hψ : ∀ (t : NNReal) (θ : ℝ),
      (∫ w, Complex.exp (Complex.I * ((θ*X t w : ℝ) : ℂ)) ∂P) =
        Complex.exp (-((t:ℝ):ℂ)*ψ θ)) :
    ∃ (F : NNReal → MeasurableSpace Ω) (L D : NNReal → Ω → NNReal)
      (ku kd : ℂ → ℂ → ℂ),
      IsAdmissibleLocalTimeAtMaximum P F X L ∧
      IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) D ∧
      (∀ (t : NNReal) (A : Set Ω), P A = 0 → MeasurableSet[F t] A) ∧
      (∀ t : NNReal, Measurable[F t] (X t)) ∧
      (∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set ℝ) (B : Set Ω),
        (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
        P {w | w ∈ B ∧ ∀ i, X (s+times i) w - X s w ∈ A i} =
          P B * P {w | ∀ i, X (times i) w ∈ A i}) ∧
      (∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            z * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*ku a z)) ∧
      (∀ (a z : ℂ), 0 ≤ a.re → 0 ≤ z.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime D r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            z * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*kd a z)) ∧
      ContinuousOn (fun p : ℂ × ℂ => ku p.1 p.2) {p | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      ContinuousOn (fun p : ℂ × ℂ => kd p.1 p.2) {p | 0 ≤ p.1.re ∧ 0 ≤ p.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (ku a) {z | 0 < z.re}) ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (kd a) {z | 0 < z.re}) ∧
      (∀ θ : ℝ, ku 0 (-Complex.I*(θ:ℂ)) * kd 0 (Complex.I*(θ:ℂ)) = ψ θ) := by sorry
