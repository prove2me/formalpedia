-- Prove2me | Theorems.hex_55.hex_c7.Thm_DeGiorgi_moserExactRegTestPow_sq_div_deriv_le_rpow_of_nonneg_lt_N
-- name    : DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow_of_nonneg_lt_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:34.922035+00:00
-- url     : https://prove2.me/theorems/55c7c297-d1bb-589d-b0c7-a539c18bdcb0
-- title:
--   De Giorgi: moser Exact Reg Test Pow sq div deriv le rpow of nonneg lt N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow sq div deriv le rpow of nonneg lt N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L668-L683
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L668-L683

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_sq_div_deriv_le_rpow_of_nonneg_lt_N
    {ε N p t : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (ht0 : 0 ≤ t) (htN : t < N) :
    (moserExactRegTestPow ε N p t) ^ 2 / deriv (moserExactRegTestPow ε N p) t ≤
      (ε + t) ^ p / (p - 1) := by sorry
