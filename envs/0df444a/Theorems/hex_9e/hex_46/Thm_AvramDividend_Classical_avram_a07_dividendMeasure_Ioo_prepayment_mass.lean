-- Prove2me | Theorems.hex_9e.hex_46.Thm_AvramDividend_Classical_avram_a07_dividendMeasure_Ioo_prepayment_mass
-- name    : AvramDividend.Classical.avram_a07_dividendMeasure_Ioo_prepayment_mass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:00:32.283782+00:00
-- url     : https://prove2.me/theorems/9e46dec3-c06e-501a-a1cd-cc3630524114
-- title:
--   Strict terminal interval dividend measure mass
-- statement:
--   The Stieltjes measure of a strictly open positive-width interval equals the terminal prepayment dividend minus the initial right limit.
-- source:
--   A07 compact Gaussian stopped Ito–Stieltjes mesh proof

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

theorem AvramDividend.Classical.avram_a07_dividendMeasure_Ioo_prepayment_mass
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ}
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s t : ℝ≥0) (hst : s < t) :
    (dividendMeasure D ω (Ioo (s : ℝ) (t : ℝ))).toReal =
      D t ω - rightLimit D s ω  := by sorry
