-- Prove2me | Theorems.hex_9a.hex_ac.Thm_DeGiorgi_moserExactRegTestPow_sq_div_deriv_le_rpow
-- name    : DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:33.3291+00:00
-- url     : https://prove2.me/theorems/9aac4a6f-7abe-54ac-89c9-742c916c9074
-- title:
--   De Giorgi: moser Exact Reg Test Pow sq div deriv le rpow
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow sq div deriv le rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L632-L666
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L632-L666

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow
    {ε N p t : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (ht0 : 0 < t) (htN : t < N) :
    (moserExactRegTestPow ε N p t) ^ 2 / deriv (moserExactRegTestPow ε N p) t ≤
      (ε + t) ^ p / (p - 1) := by sorry
