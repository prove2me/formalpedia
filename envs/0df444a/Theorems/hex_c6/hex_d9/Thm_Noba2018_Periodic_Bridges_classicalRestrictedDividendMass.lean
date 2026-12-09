-- Prove2me | Theorems.hex_c6.hex_d9.Thm_Noba2018_Periodic_Bridges_classicalRestrictedDividendMass
-- name    : Noba2018.Periodic.Bridges.classicalRestrictedDividendMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:01:47.093566+00:00
-- url     : https://prove2.me/theorems/c6d9d070-6864-546a-bc0c-8fa5f76b8d55
-- title:
--   ClassicalRestrictedDividendMass
-- statement:
--   Localize the actual classical dividend measure at a cofinal source cutoff and preserve the original payment convention at ruin.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- The actual accumulated payable mass, frozen at a finite closed stopped
horizon. At positive ruin this excludes the payment right atom. At zero it
includes the admissible initial atom, even if ruin is immediate. -/
noncomputable def classicalFrozenPaid (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) (θ t : ℝ≥0) : ℝ :=
  if t < θ then rightLimit D t ω
  else if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then rightLimit D θ ω
  else D θ ω

/-- The frozen cumulative mass is exactly the distribution function of the
classical dividends restricted to the true payable times and closed local horizon.
This distinguishes a strictly positive ruin endpoint from the initial atom. -/

theorem Noba2018.Periodic.Bridges.classicalRestrictedDividendMass (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ) (x : ℝ)
    (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (θ t : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    ((dividendMeasure D ω).restrict
        (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))) (Icc 0 (t : ℝ)) =
      ENNReal.ofReal (classicalFrozenPaid X D x ω θ t) := by sorry
