-- Prove2me | Theorems.hex_c5.hex_90.Thm_DeGiorgi_moserSmoothClip_eq_zero_of_nonpos
-- name    : DeGiorgi.moserSmoothClip_eq_zero_of_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:28.18106+00:00
-- url     : https://prove2.me/theorems/c5907ef3-6436-5dc4-a5cb-65471e552d4b
-- title:
--   De Giorgi: moser Smooth Clip eq zero of nonpos
-- statement:
--   The De Giorgi construction uses the moser Smooth Clip eq zero of nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L47-L57
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L47-L57

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserSmoothClip_eq_zero_of_nonpos
    {ε N t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : t ≤ 0) :
    moserSmoothClip ε N t = 0 := by sorry
