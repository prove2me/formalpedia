-- Prove2me | Theorems.hex_c5.hex_23.Thm_DeGiorgi_moserExactRegPow_deriv_bounded
-- name    : DeGiorgi.moserExactRegPow_deriv_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:01.451046+00:00
-- url     : https://prove2.me/theorems/c523ea0d-6971-596f-b50a-0b10657e90cb
-- title:
--   De Giorgi: moser Exact Reg Pow deriv bounded
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Pow deriv bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L448-L492
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L448-L492

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegPow_deriv_bounded
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ∃ M, ∀ t, |deriv (moserExactRegPow ε N p) t| ≤ M := by sorry
