-- Prove2me | Theorems.hex_71.hex_e0.Thm_DeGiorgi_moserRadius_le_one
-- name    : DeGiorgi.moserRadius_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:40:39.418378+00:00
-- url     : https://prove2.me/theorems/71e02fbf-844c-55e1-8b7c-6efd7656c4e1
-- title:
--   De Giorgi: moser Radius le one
-- statement:
--   The De Giorgi construction uses the moser Radius le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L68-L74
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L68-L74

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserRadius_le_one (n : ℕ) :
    moserRadius n ≤ 1 := by sorry
