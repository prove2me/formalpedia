-- Prove2me | Theorems.hex_d6.hex_8a.Thm_DeGiorgi_moserExactRegPow_deriv_sq_le_const_mul_testDeriv
-- name    : DeGiorgi.moserExactRegPow_deriv_sq_le_const_mul_testDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:49.726403+00:00
-- url     : https://prove2.me/theorems/d68a2336-457a-58d9-a69a-19859e4c5b73
-- title:
--   De Giorgi: moser Exact Reg Pow deriv sq le const mul test Deriv
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow deriv sq le const mul test Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L581-L603
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L581-L603

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_deriv_sq_le_const_mul_testDeriv
    {ε N p t : ℝ} (hε : 0 < ε) (hp : 1 < p)
    (ht0 : 0 < t) (htN : t < N) :
    (deriv (moserExactRegPow ε N p) t) ^ 2 ≤
      (p ^ 2 / (4 * (p - 1))) * deriv (moserExactRegTestPow ε N p) t := by sorry
