-- Prove2me | Theorems.hex_c2.hex_16.Thm_DeGiorgi_one_lt_moserExponentSeq
-- name    : DeGiorgi.one_lt_moserExponentSeq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:41:02.945492+00:00
-- url     : https://prove2.me/theorems/c2163170-866e-531b-80f5-c965c7ad8561
-- title:
--   De Giorgi: one lt moser Exponent Seq
-- statement:
--   The De Giorgi construction uses the one lt moser Exponent Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L126-L132
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L126-L132

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.one_lt_moserExponentSeq (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 1 < p₀) (n : ℕ) :
    1 < moserExponentSeq d p₀ n := by sorry
