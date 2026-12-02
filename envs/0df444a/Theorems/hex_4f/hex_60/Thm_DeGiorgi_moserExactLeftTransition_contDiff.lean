-- Prove2me | Theorems.hex_4f.hex_60.Thm_DeGiorgi_moserExactLeftTransition_contDiff
-- name    : DeGiorgi.moserExactLeftTransition_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:17.897534+00:00
-- url     : https://prove2.me/theorems/4f608219-0c14-59d5-8b86-368cf475a457
-- title:
--   De Giorgi: moser Exact Left Transition cont Diff
-- statement:
--   The De Giorgi construction uses the moser Exact Left Transition cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L400-L405
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L400-L405

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactLeftTransition_contDiff
    {ε : ℝ} (_hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (moserExactLeftTransition ε) := by sorry
