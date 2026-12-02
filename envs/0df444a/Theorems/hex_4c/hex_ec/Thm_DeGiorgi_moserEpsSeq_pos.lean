-- Prove2me | Theorems.hex_4c.hex_ec.Thm_DeGiorgi_moserEpsSeq_pos
-- name    : DeGiorgi.moserEpsSeq_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:42:57.421405+00:00
-- url     : https://prove2.me/theorems/4cec8aff-6a97-55be-92c7-fdac93c39846
-- title:
--   De Giorgi: moser Eps Seq pos
-- statement:
--   The De Giorgi construction uses the moser Eps Seq pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L723-L725
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L723-L725

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserEpsSeq_pos (n : ℕ) : 0 < moserEpsSeq n := by sorry
