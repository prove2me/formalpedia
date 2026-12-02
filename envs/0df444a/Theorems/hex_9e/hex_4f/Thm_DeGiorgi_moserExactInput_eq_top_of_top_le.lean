-- Prove2me | Theorems.hex_9e.hex_4f.Thm_DeGiorgi_moserExactInput_eq_top_of_top_le
-- name    : DeGiorgi.moserExactInput_eq_top_of_top_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:28.714192+00:00
-- url     : https://prove2.me/theorems/9e4fc38f-3b21-5de1-a8b1-85064ea69dd3
-- title:
--   De Giorgi: moser Exact Input eq top of top le
-- statement:
--   The De Giorgi construction uses the moser Exact Input eq top of top le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L295-L301
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L295-L301

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactInput_eq_top_of_top_le
    {ε N t : ℝ} (ht : N + 1 ≤ t) :
    moserExactInput ε N t = N := by sorry
