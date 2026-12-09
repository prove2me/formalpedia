-- Prove2me | Theorems.hex_af.hex_f5.Thm_Renaud2019_Parisian_Bridges_dividendIcoMassDifference
-- name    : Renaud2019.Parisian.Bridges.dividendIcoMassDifference
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:47.211806+00:00
-- url     : https://prove2.me/theorems/aff5e4c4-4f6a-5c05-87a5-fd52786acbed
-- title:
--   Dividend ico mass difference
-- statement:
--   The dividend ico mass difference step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.dividendIcoMassDifference {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (s t : ℝ≥0) (hst : s ≤ t) :
    (dividendMeasure D ω).real (Ico (s:ℝ) (t:ℝ)) = D t ω-D s ω := by sorry
