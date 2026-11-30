-- Prove2me | Theorems.hex_da.hex_e5.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_cell_reserve_gap
-- name    : AvramDividend.Classical.avram_locmoll_band_eligible_cell_reserve_gap
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:16:48.684929+00:00
-- url     : https://prove2.me/theorems/dae51619-7524-463e-b0bb-c2930ac55009
-- title:
--   Ordered corrected cell reserve gap equals the exact eligible cell mass
-- statement:
--   Ordered corrected cell reserve gap equals the exact eligible cell mass
-- source:
--   Capped stopped source uniform envelope

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_eligible_cell_reserve_gap
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (θ l r : ℝ≥0) (hlr : l < r) (hrθ : r ≤ θ)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))
    let z := x + X.X r ω - rightLimit D l ω
    let b := if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
    b ≤ z ∧ z-b = (μ (Ioc (l : ℝ) (r : ℝ))).toReal := by sorry
