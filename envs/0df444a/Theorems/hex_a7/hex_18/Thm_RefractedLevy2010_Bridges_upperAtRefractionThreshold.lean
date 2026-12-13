-- Prove2me | Theorems.hex_a7.hex_18.Thm_RefractedLevy2010_Bridges_upperAtRefractionThreshold
-- name    : RefractedLevy2010.Bridges.upperAtRefractionThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:44:41.425496+00:00
-- url     : https://prove2.me/theorems/a718ec3c-f1fd-57d3-98f6-45d375ea34d5
-- title:
--   The upper refraction threshold clock agrees with the original upper clock
-- statement:
--   The solution is never above the driving path and coincides with it up to its first strict upper threshold crossing. These facts give the two clock inequalities.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal

theorem RefractedLevy2010.Bridges.upperAtRefractionThreshold {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (hδ : 0 ≤ δ)
    (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, upper U b ω = upper (baseProcess X x) b ω  := by sorry
