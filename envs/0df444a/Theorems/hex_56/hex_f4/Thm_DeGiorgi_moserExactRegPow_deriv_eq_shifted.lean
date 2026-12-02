-- Prove2me | Theorems.hex_56.hex_f4.Thm_DeGiorgi_moserExactRegPow_deriv_eq_shifted
-- name    : DeGiorgi.moserExactRegPow_deriv_eq_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:00.242401+00:00
-- url     : https://prove2.me/theorems/56f4bccf-66c4-5236-9aae-42a5a9f77f8e
-- title:
--   De Giorgi: moser Exact Reg Pow deriv eq shifted
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow deriv eq shifted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L545-L548
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L545-L548

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_deriv_eq_shifted
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 < t) (htN : t < N) :
    deriv (moserExactRegPow ε N p) t = (p / 2) * (ε + t) ^ (p / 2 - 1) := by sorry
