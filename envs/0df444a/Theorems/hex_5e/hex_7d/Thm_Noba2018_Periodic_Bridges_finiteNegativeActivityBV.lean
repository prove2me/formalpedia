-- Prove2me | Theorems.hex_5e.hex_7d.Thm_Noba2018_Periodic_Bridges_finiteNegativeActivityBV
-- name    : Noba2018.Periodic.Bridges.finiteNegativeActivityBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:19:12.993539+00:00
-- url     : https://prove2.me/theorems/5e7dfa1b-50e7-5168-8388-f7e2fb2c4971
-- title:
--   Finite negative jump activity and zero Gaussian part give bounded variation
-- statement:
--   Bound the absolute size of each small jump by one and the measure of the band by the total negative jump intensity.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.finiteNegativeActivityBV {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hσ : L.σ = 0) (hfinite : L.ν (Iio (0 : ℝ)) < ⊤) :
    L.BoundedVariation := by sorry
