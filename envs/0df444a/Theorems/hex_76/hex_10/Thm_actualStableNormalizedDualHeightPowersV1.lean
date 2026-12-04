-- Prove2me | Theorems.hex_76.hex_10.Thm_actualStableNormalizedDualHeightPowersV1
-- name    : actualStableNormalizedDualHeightPowersV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:24:01.86197+00:00
-- url     : https://prove2.me/theorems/761080f0-4c22-59c1-bb2d-cf42a61c9d64
-- title:
--   Normalized stable dual ladder clocks with genuine height powers
-- statement:
--   For actual ascending and descending admissible ladder clocks of a strictly stable Lévy process, with descending regularity, the ascending clock can be kept fixed while the descending clock is positively rescaled. Their genuine bivariate exponents satisfy exact unit Wiener–Hopf normalization, and their real height exponents are positive constants times the powers with indices αρ and α(1−ρ).
-- source:
--   Kyprianou (2006), Exercise 7.4: actual normalized dual stable ladder-height powers.

import Theorems.hex_8f.hex_64.Thm_rogozinStableSignedRegularityAndNegativeScalingV1
import Theorems.hex_8f.hex_d8.Thm_rogozinActualStableWienerHopfExtensionV1
import Theorems.hex_e7.hex_4d.Thm_rogozinActualRealLadderExponentFromComplexV1
import Theorems.hex_1b.hex_39.Thm_rogozinActualStableHeightPowerSingleClockV1
import Theorems.hex_8b.hex_c6.Thm_rogozinNontrivialBoundaryForcesPositiveHeightConstantV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_55.hex_a2.Thm_noncompoundCharacteristicExponentNotZeroV1
import Theorems.hex_c6.hex_36.Thm_actualDualRegularLaddersNormalizeDescendingClockOnlyV1
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualStableNormalizedDualHeightPowersV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (Lup Ldown : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hLup : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLdown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hRdown : IsRegularFor P (fun t w => -X t w) 0 (Ici 0))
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
    let H (Z : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
        (k : ℂ → ℂ → ℂ) (C p : ℝ) : Prop :=
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L r w
          if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum Z (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*k a b)) ∧
      0 < C ∧ (∀ s : ℝ, 0 < s → (k 0 (s:ℂ)).re = C*s^p)
    ∃ (L' : NNReal → Ω → NNReal) (ku kd : ℂ → ℂ → ℂ) (Cu Cd : ℝ),
      IsAdmissibleLocalTimeAtMaximum P F N L' ∧
      H X Lup ku Cu (alpha*rho) ∧ H N L' kd Cd (alpha*(1-rho)) ∧
      (∀ θ : ℝ, ku 0 (-(Complex.I*(θ:ℂ))) * kd 0 (Complex.I*(θ:ℂ)) = psi θ) := by sorry
