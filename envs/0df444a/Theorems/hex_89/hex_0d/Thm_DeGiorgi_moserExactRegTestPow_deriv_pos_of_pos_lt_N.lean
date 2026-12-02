-- Prove2me | Theorems.hex_89.hex_0d.Thm_DeGiorgi_moserExactRegTestPow_deriv_pos_of_pos_lt_N
-- name    : DeGiorgi.moserExactRegTestPow_deriv_pos_of_pos_lt_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:25.526498+00:00
-- url     : https://prove2.me/theorems/890dd6fd-0a46-5f80-8d28-69b83c6554e5
-- title:
--   De Giorgi: moser Exact Reg Test Pow deriv pos of pos lt N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow deriv pos of pos lt N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L560-L566
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L560-L566

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_deriv_pos_of_pos_lt_N
    {ε N p t : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (ht0 : 0 < t) (htN : t < N) :
    0 < deriv (moserExactRegTestPow ε N p) t := by sorry
