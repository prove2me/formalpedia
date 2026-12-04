-- Prove2me | Theorems.hex_c5.hex_da.Thm_rogozinActualStableDualHeightRenewalPairV1
-- name    : rogozinActualStableDualHeightRenewalPairV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:24:03.204014+00:00
-- url     : https://prove2.me/theorems/c5dad4e3-b5ff-59ef-8292-94038d3cb9ca
-- title:
--   Actual ascending and descending stable ladder height renewal measures
-- statement:
--   On a complete space, stable marginal scaling and strictly positive masses on both sides yield actual admissible local times for the process and its reflection. The two actual scalar ladder height exponents have positive power forms, with indices α ρ and α (1−ρ), and their occupation renewal measures have the reciprocal scalar Laplace transforms.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.7

import Theorems.hex_8f.hex_64.Thm_rogozinStableSignedRegularityAndNegativeScalingV1
import Theorems.hex_6a.hex_39.Thm_rogozinConstantPositivityPrecludesCompoundPoissonV1
import Theorems.hex_8f.hex_d8.Thm_rogozinActualStableWienerHopfExtensionV1
import Theorems.hex_e7.hex_4d.Thm_rogozinActualRealLadderExponentFromComplexV1
import Theorems.hex_1b.hex_39.Thm_rogozinActualStableHeightPowerSingleClockV1
import Theorems.hex_8b.hex_c6.Thm_rogozinNontrivialBoundaryForcesPositiveHeightConstantV1
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_b1.hex_75.Thm_actualScalarRenewalPotentialLaplaceFromTimeTestsV1
import Theorems.hex_41.hex_c0.Thm_simultaneousRegularAdmissibleLaddersOnCompletedNaturalFiltrationV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem rogozinActualStableDualHeightRenewalPairV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (psi : ℝ → ℂ)
    (hPsi : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * psi theta))
    (alpha rho : ℝ) (ha : 0 < alpha) (hRho : 0 < rho ∧ rho < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal rho)
    (c : ENNReal) (hc : 0 < c)
    (hStrict : ∀ t : NNReal, 0 < t → c ≤ P {w | 0 < X t w}) :
    let N := fun t w => -X t w
    let H (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
        (U : Measure ℝ) (C p : ℝ) : Prop :=
      IsAdmissibleLocalTimeAtMaximum P F X L ∧ 0 < C ∧
      (∃ φ : ℝ → ℝ,
        (∀ b : ℝ, 0 < b → φ b = C*b^p) ∧
        (∀ (t : NNReal) (b : ℝ), 0 ≤ b →
          (∫ w, let u := inverseLocalTime L t w
            if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
            Real.exp (-(t:ℝ)*φ b))) ∧
      (∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
        P {w | let t := inverseLocalTime L s.toNNReal w
          t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume) ∧
      ∀ b : ℝ, 0 < b →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂U) = (ENNReal.ofReal (C*b^p))⁻¹
    ∃ (F : NNReal → MeasurableSpace Ω) (Lup Ldown : NNReal → Ω → NNReal)
      (Uup Udown : Measure ℝ) (Cplus Cminus : ℝ),
      ¬ IsSubordinatorProcess P X ∧ ¬ IsSubordinatorProcess P N ∧
      H X F Lup Uup Cplus (alpha*rho) ∧
      H N F Ldown Udown Cminus (alpha*(1-rho)) := by sorry
