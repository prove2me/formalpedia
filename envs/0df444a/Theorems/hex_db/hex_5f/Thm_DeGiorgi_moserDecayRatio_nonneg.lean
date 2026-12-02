-- Prove2me | Theorems.hex_db.hex_5f.Thm_DeGiorgi_moserDecayRatio_nonneg
-- name    : DeGiorgi.moserDecayRatio_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T19:39:28.951859+00:00
-- url     : https://prove2.me/theorems/db5f6159-9bea-56c6-8234-ceaf280db600
-- title:
--   De Giorgi: moser Decay Ratio nonneg
-- statement:
--   The De Giorgi construction uses the moser Decay Ratio nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L30-L35
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/Sequences.lean#L30-L35

import Definitions.hex_4a.hex_ed.Def_DeGiorgi_MoserIteration_Constants
import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]

theorem DeGiorgi.moserDecayRatio_nonneg (hd : 2 < (d : ℝ)) :
    0 ≤ moserDecayRatio d := by sorry
