-- Prove2me | Theorems.hex_62.hex_be.Thm_DeGiorgi_moserExactBase_ne_zero
-- name    : DeGiorgi.moserExactBase_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:35:56.929646+00:00
-- url     : https://prove2.me/theorems/62bef32c-cc37-5823-b933-d88d90d2f615
-- title:
--   De Giorgi: moser Exact Base ne zero
-- statement:
--   The De Giorgi construction uses the moser Exact Base ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L422-L432
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L422-L432

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactBase_ne_zero
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ∀ t : ℝ, ε + moserExactInput ε N t ≠ 0 := by sorry
