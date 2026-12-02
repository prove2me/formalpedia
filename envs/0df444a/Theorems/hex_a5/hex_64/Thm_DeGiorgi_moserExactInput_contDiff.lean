-- Prove2me | Theorems.hex_a5.hex_64.Thm_DeGiorgi_moserExactInput_contDiff
-- name    : DeGiorgi.moserExactInput_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:47.358161+00:00
-- url     : https://prove2.me/theorems/a564e3cb-3d43-51bb-ac42-215e95e0419b
-- title:
--   De Giorgi: moser Exact Input cont Diff
-- statement:
--   The De Giorgi construction uses the moser Exact Input cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L407-L420
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L407-L420

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactInput_contDiff
    {ε N : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (moserExactInput ε N) := by sorry
