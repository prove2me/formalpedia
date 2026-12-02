-- Prove2me | Theorems.hex_8c.hex_9d.Thm_DeGiorgi_moserExactInput_hasDerivAt_zero
-- name    : DeGiorgi.moserExactInput_hasDerivAt_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:16.747666+00:00
-- url     : https://prove2.me/theorems/8c9d76fa-2db7-5987-a891-886f521e09ff
-- title:
--   De Giorgi: moser Exact Input has Deriv At zero
-- statement:
--   The De Giorgi construction uses the moser Exact Input has Deriv At zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L492-L514
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L492-L514

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactInput_hasDerivAt_zero
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N) :
    HasDerivAt (moserExactInput ε N) 1 0 := by sorry
