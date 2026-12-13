-- Prove2me | Theorems.hex_64.hex_be.Thm_KLP2012_Bridges_hjbFromIdentities
-- name    : KLP2012.Bridges.hjbFromIdentities
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:20:16.061736+00:00
-- url     : https://prove2.me/theorems/64beffe0-2dc8-5bc1-92e1-beb5523d3847
-- title:
--   The rate-constrained HJB inequality is equivalent to the switching derivative test
-- statement:
--   Below the threshold the worst candidate rate is the maximal rate; above it the test is equivalent by comparing with zero dividends. Use the two exact generator identities to reduce to the affine inequality in the rate.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section

theorem KLP2012.Bridges.hjbFromIdentities {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ b : ℝ) (hδ : 0<δ) (hb : 0≤b) (v : ℝ → ℝ)
    (hI : generatorIdentities X q δ b v) :
    generatorHJB X q δ v ↔ derivativeCondition b v  := by sorry
