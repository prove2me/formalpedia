-- Prove2me | Theorems.hex_83.hex_74.Thm_AvramDividend_Classical_avram_locmoll_frozen_dividend_measure_prefix
-- name    : AvramDividend.Classical.avram_locmoll_frozen_dividend_measure_prefix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:33:13.280993+00:00
-- url     : https://prove2.me/theorems/8374994c-92cb-5d4b-a46c-6558456cdbf2
-- title:
--   Dividend Stieltjes measure agrees on the strict prefix of a frozen strategy
-- statement:
--   If two left-continuous dividend strategies agree through a given time, their dividend measures restricted to the strict prefix agree.
-- source:
--   Supporting 86a88792-93f3-4f00-b45d-6c5293c328a5; stopped strategy and positive-reserve translation.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_frozen_dividend_measure_prefix
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝓕 𝓖 : Filtration ℝ≥0 mΩ)
    (D E : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hE : IsDividendStrategy 𝓖 E)
    (ω : Ω) (τ : ℝ≥0) (hEq : ∀ t ≤ τ, E t ω = D t ω) :
    (dividendMeasure E ω).restrict (Ico (0 : ℝ) (τ : ℝ)) =
      (dividendMeasure D ω).restrict (Ico (0 : ℝ) (τ : ℝ)) := by sorry
