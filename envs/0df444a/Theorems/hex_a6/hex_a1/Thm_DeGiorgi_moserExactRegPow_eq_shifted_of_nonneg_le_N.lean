-- Prove2me | Theorems.hex_a6.hex_a1.Thm_DeGiorgi_moserExactRegPow_eq_shifted_of_nonneg_le_N
-- name    : DeGiorgi.moserExactRegPow_eq_shifted_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:45.939086+00:00
-- url     : https://prove2.me/theorems/a6a1b6c1-545f-5b79-bce5-f5f173519097
-- title:
--   De Giorgi: moser Exact Reg Pow eq shifted of nonneg le N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow eq shifted of nonneg le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L390-L393
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L390-L393

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_eq_shifted_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) :
    moserExactRegPow ε N p t = (ε + t) ^ (p / 2) - ε ^ (p / 2) := by sorry
