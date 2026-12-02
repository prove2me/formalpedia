-- Prove2me | Theorems.hex_88.hex_d7.Thm_DeGiorgi_moserRadius_pos
-- name    : DeGiorgi.moserRadius_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:40:43.09916+00:00
-- url     : https://prove2.me/theorems/88d7f2c3-fc7d-5fda-8ef6-9134372e9b90
-- title:
--   De Giorgi: moser Radius pos
-- statement:
--   The De Giorgi construction uses the moser Radius pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L76-L79
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L76-L79

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserRadius_pos (n : ℕ) :
    0 < moserRadius n := by sorry
