-- Prove2me | Theorems.hex_77.hex_15.Thm_DeGiorgi_moserRegTestPow_eq_shifted_on_midrange
-- name    : DeGiorgi.moserRegTestPow_eq_shifted_on_midrange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:30.656155+00:00
-- url     : https://prove2.me/theorems/77157e50-142b-55f3-a3fc-a8d2890903f4
-- title:
--   De Giorgi: moser Reg Test Pow eq shifted on midrange
-- statement:
--   The De Giorgi construction uses the moser Reg Test Pow eq shifted on midrange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L220-L223
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L220-L223

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegTestPow_eq_shifted_on_midrange
    {ε N p t : ℝ} (hε : 0 < ε) (hεt : ε ≤ t) (htN : t ≤ N) :
    moserRegTestPow ε N p t = (ε + t) ^ (p - 1) - ε ^ (p - 1) := by sorry
