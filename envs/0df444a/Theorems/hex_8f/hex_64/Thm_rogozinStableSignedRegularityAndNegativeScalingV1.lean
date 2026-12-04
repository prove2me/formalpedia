-- Prove2me | Theorems.hex_8f.hex_64.Thm_rogozinStableSignedRegularityAndNegativeScalingV1
-- name    : rogozinStableSignedRegularityAndNegativeScalingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:09:22.8218+00:00
-- url     : https://prove2.me/theorems/8f64e3a4-77e3-50a2-bf86-c468e3080a57
-- title:
--   Two regular stable ladder directions and reflected marginal scaling
-- statement:
--   For a real Lévy process with stable marginal scaling, fixed weakly positive mass rho strictly between zero and one, and a uniform positive lower bound on strict positivity, both it and its reflection are regular for the nonnegative half-line and neither is a subordinator. The reflected process satisfies the same stable one-dimensional scaling law.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.4 and Proposition 7.13

import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_1a.hex_3d.Thm_Kyprianou_Ch06_WorkerC_positiveEntranceZeroOne
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

theorem rogozinStableSignedRegularityAndNegativeScalingV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (alpha rho : ℝ) (hX : IsRealLevyProcess P X) (hRho : 0 < rho ∧ rho < 1)
    (hStable : ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | X t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*X 1 w ∈ B})
    (hPos : ∀ t : NNReal, 0 < t → P {w | 0 ≤ X t w} = ENNReal.ofReal rho)
    (c : ENNReal) (hc : 0 < c)
    (hStrictPos : ∀ t : NNReal, 0 < t → c ≤ P {w | 0 < X t w}) :
    let N := fun t w => -X t w
    IsRegularFor P X 0 (Ici 0) ∧ IsRegularFor P N 0 (Ici 0) ∧
    (¬ IsSubordinatorProcess P X) ∧ (¬ IsSubordinatorProcess P N) ∧
    ∀ t : NNReal, 0 < t → ∀ B : Set ℝ, MeasurableSet B →
      P {w | N t w ∈ B} = P {w | ((t:ℝ)^(1/alpha))*N 1 w ∈ B} := by sorry
