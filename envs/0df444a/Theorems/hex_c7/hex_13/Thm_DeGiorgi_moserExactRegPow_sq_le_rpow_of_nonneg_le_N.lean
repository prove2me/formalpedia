-- Prove2me | Theorems.hex_c7.hex_13.Thm_DeGiorgi_moserExactRegPow_sq_le_rpow_of_nonneg_le_N
-- name    : DeGiorgi.moserExactRegPow_sq_le_rpow_of_nonneg_le_N
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:32.680565+00:00
-- url     : https://prove2.me/theorems/c713dae7-1457-5741-a8c4-7b884da5e115
-- title:
--   De Giorgi: moser Exact Reg Pow sq le rpow of nonneg le N
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow sq le rpow of nonneg le N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L618-L630
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L618-L630

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_sq_le_rpow_of_nonneg_le_N
    {ε N p t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (htN : t ≤ N) (hp : 1 < p) :
    moserExactRegPow ε N p t ^ 2 ≤ (ε + t) ^ p := by sorry
