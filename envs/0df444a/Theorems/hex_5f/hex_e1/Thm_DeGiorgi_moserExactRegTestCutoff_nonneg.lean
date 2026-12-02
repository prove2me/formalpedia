-- Prove2me | Theorems.hex_5f.hex_e1.Thm_DeGiorgi_moserExactRegTestCutoff_nonneg
-- name    : DeGiorgi.moserExactRegTestCutoff_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:58.375519+00:00
-- url     : https://prove2.me/theorems/5fe18e23-4dde-5a6b-bb43-2ef24295383c
-- title:
--   De Giorgi: moser Exact Reg Test Cutoff nonneg
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Cutoff nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L217-L233
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L217-L233

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.moserExactRegTestCutoff_nonneg
    {u η : E → ℝ} {ε N p : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N) (hp : 1 < p)
    (hbound : ∀ x, x ∈ tsupport η → max (u x) 0 ≤ N) :
    ∀ x, 0 ≤ moserExactRegTestCutoff η u ε N p x := by sorry
