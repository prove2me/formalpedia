-- Prove2me | Theorems.hex_c1.hex_67.Thm_DeGiorgi_moserExactRegTestPow_deriv_bounded
-- name    : DeGiorgi.moserExactRegTestPow_deriv_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:38:02.03049+00:00
-- url     : https://prove2.me/theorems/c167d737-865c-50b1-b3fb-f8e77498391e
-- title:
--   De Giorgi: moser Exact Reg Test Pow deriv bounded
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow deriv bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L494-L538
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L494-L538

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_deriv_bounded
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ∃ M, ∀ t, |deriv (moserExactRegTestPow ε N p) t| ≤ M := by sorry
