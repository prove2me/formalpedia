-- Prove2me | Theorems.hex_5e.hex_fd.Thm_DeGiorgi_moserRegTestPow_deriv_bounded
-- name    : DeGiorgi.moserRegTestPow_deriv_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:30.596896+00:00
-- url     : https://prove2.me/theorems/5efdb40f-b4e5-5f31-a037-3124c8fef202
-- title:
--   De Giorgi: moser Reg Test Pow deriv bounded
-- statement:
--   The De Giorgi construction uses the moser Reg Test Pow deriv bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L225-L253
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L225-L253

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegTestPow_deriv_bounded
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ∃ M, ∀ t, |deriv (moserRegTestPow ε N p) t| ≤ M := by sorry
