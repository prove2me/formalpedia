-- Prove2me | Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
-- name    : KLP2012.Bridges.valueBelowThreshold
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:16:22.513805+00:00
-- url     : https://prove2.me/theorems/b78c29cb-909f-5a70-a8f6-51239a2fb248
-- title:
--   The explicit refraction value reduces to the scale quotient below the threshold
-- statement:
--   Both oriented shifted-scale integrals vanish below the threshold because their scale arguments are negative away from a null endpoint.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section

theorem KLP2012.Bridges.valueBelowThreshold (W V : ℝ → ℝ) (q δ φ b x : ℝ) (hV : ∀ y<0,V y=0)
    (hx : x≤b) : refractionValue V W q δ φ b x=W x/hFunction V W q δ φ b  := by sorry
