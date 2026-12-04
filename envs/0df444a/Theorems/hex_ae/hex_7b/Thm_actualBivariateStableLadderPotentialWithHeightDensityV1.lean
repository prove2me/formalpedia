-- Prove2me | Theorems.hex_ae.hex_7b.Thm_actualBivariateStableLadderPotentialWithHeightDensityV1
-- name    : actualBivariateStableLadderPotentialWithHeightDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:08:59.906739+00:00
-- url     : https://prove2.me/theorems/ae7b94fc-ce19-5f06-a96f-228b7b06ed0b
-- title:
--   Actual stable ladder renewal measure with a power height density
-- statement:
--   On a complete probability space, an actual admissible inverse ladder clock has a bivariate renewal measure. If its height Laplace exponent is a positive power, the genuine height marginal is the resulting positive-half-line power density.
-- source:
--   Kyprianou (2006), Exercise 7.4: actual stable bivariate ladder potential.

import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Theorems.hex_80.hex_ba.Thm_actualLadderPotentialRealLaplaceOnAnySpaceV1
import Theorems.hex_77.hex_62.Thm_measureWithStablePowerLaplaceHasRenewalDensityV1
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
open MeasureTheory Set Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

theorem actualBivariateStableLadderPotentialWithHeightDensityV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then 0 else Complex.exp (-(a * (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ a b))
    (C p : ℝ) (hC : 0 < C) (hp : 0 < p)
    (hPower : ∀ s : ℝ, 0 < s → (κ 0 (s:ℂ)).re = C*s^p) :
    ∃ U : Measure (NNReal × ℝ),
      (∀ B : Set (NNReal × ℝ), MeasurableSet B →
        U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime L s.toNNReal w
          t ≠ ⊤ ∧ (t.untopD 0,runningMaximum X (t.untopD 0) w) ∈ B} ∂volume) ∧
      ∃ A : ℝ, 0 < A ∧ U.map Prod.snd = (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun z : ℝ => ENNReal.ofReal (A*z^(p-1))) := by sorry
