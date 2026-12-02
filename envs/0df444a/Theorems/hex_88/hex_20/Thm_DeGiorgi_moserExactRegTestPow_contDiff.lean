-- Prove2me | Theorems.hex_88.hex_20.Thm_DeGiorgi_moserExactRegTestPow_contDiff
-- name    : DeGiorgi.moserExactRegTestPow_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:26.9347+00:00
-- url     : https://prove2.me/theorems/88203d9e-2ecb-5a9d-b1aa-9a9988eed9ec
-- title:
--   De Giorgi: moser Exact Reg Test Pow cont Diff
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Pow cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L441-L446
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L441-L446

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestPow_contDiff
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (moserExactRegTestPow ε N p) := by sorry
