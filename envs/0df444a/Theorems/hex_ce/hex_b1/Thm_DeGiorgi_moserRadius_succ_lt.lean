-- Prove2me | Theorems.hex_ce.hex_b1.Thm_DeGiorgi_moserRadius_succ_lt
-- name    : DeGiorgi.moserRadius_succ_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:40:43.95328+00:00
-- url     : https://prove2.me/theorems/ceb19660-8ebc-5842-a63f-3748caf61c6d
-- title:
--   De Giorgi: moser Radius succ lt
-- statement:
--   The De Giorgi construction uses the moser Radius succ lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L88-L93
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L88-L93

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserRadius_succ_lt (n : ℕ) :
    moserRadius (n + 1) < moserRadius n := by sorry
