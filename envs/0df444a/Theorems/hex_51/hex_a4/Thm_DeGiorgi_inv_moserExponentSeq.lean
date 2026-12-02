-- Prove2me | Theorems.hex_51.hex_a4.Thm_DeGiorgi_inv_moserExponentSeq
-- name    : DeGiorgi.inv_moserExponentSeq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:41:00.740672+00:00
-- url     : https://prove2.me/theorems/51a4192d-3b42-5a7b-b9ef-d36b24e269de
-- title:
--   De Giorgi: inv moser Exponent Seq
-- statement:
--   The De Giorgi construction uses the inv moser Exponent Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L134-L143
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L134-L143

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.inv_moserExponentSeq (hd : 2 < (d : ℝ)) {p₀ : ℝ} (hp₀ : 0 < p₀) (n : ℕ) :
    1 / moserExponentSeq d p₀ n = moserDecayRatio d ^ n / p₀ := by sorry
