-- Prove2me | Theorems.hex_51.hex_9d.Thm_DeGiorgi_moserExactInput_nonneg_of_nonneg
-- name    : DeGiorgi.moserExactInput_nonneg_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:37.595042+00:00
-- url     : https://prove2.me/theorems/519da0b9-bc9b-52ed-862e-d79f2fff43d6
-- title:
--   De Giorgi: moser Exact Input nonneg of nonneg
-- statement:
--   The De Giorgi construction uses the moser Exact Input nonneg of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L358-L378
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L358-L378

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactInput_nonneg_of_nonneg
    {ε N t : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) (ht : 0 ≤ t) :
    0 ≤ moserExactInput ε N t := by sorry
