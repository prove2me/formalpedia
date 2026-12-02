-- Prove2me | Theorems.hex_66.hex_5b.Thm_DeGiorgi_moserSmoothClip_eq_self_on_midrange
-- name    : DeGiorgi.moserSmoothClip_eq_self_on_midrange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:30.580158+00:00
-- url     : https://prove2.me/theorems/665bc542-e7c3-5644-8c51-775867221d78
-- title:
--   De Giorgi: moser Smooth Clip eq self on midrange
-- statement:
--   The De Giorgi construction uses the moser Smooth Clip eq self on midrange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L59-L69
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L59-L69

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserSmoothClip_eq_self_on_midrange
    {ε N t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (htN : t ≤ N) :
    moserSmoothClip ε N t = t := by sorry
