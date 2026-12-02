-- Prove2me | Theorems.hex_a4.hex_38.Thm_DeGiorgi_moserRegPow_contDiff
-- name    : DeGiorgi.moserRegPow_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:03.56416+00:00
-- url     : https://prove2.me/theorems/a4381430-e29a-5d57-9e50-f2df8f32641a
-- title:
--   De Giorgi: moser Reg Pow cont Diff
-- statement:
--   The De Giorgi construction uses the moser Reg Pow cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L112-L138
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Profiles.lean#L112-L138

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserRegPow_contDiff {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (moserRegPow ε N p) := by sorry
