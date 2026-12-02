-- Prove2me | Theorems.hex_88.hex_9f.Thm_DeGiorgi_moserExactRegTestPow_deriv_eq_zero
-- name    : DeGiorgi.moserExactRegTestPow_deriv_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:04.013638+00:00
-- url     : https://prove2.me/theorems/889f50ff-1126-580a-bf5d-b748fc2206ce
-- title:
--   De Giorgi: moser Exact Reg Test Pow deriv eq zero
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow deriv eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L555-L558
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L555-L558

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_deriv_eq_zero
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 < N) :
    deriv (moserExactRegTestPow ε N p) 0 = (p - 1) * ε ^ (p - 2) := by sorry
