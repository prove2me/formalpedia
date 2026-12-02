-- Prove2me | Theorems.hex_60.hex_07.Thm_DeGiorgi_moserPosPartWitness_restrict_grad_zero_on_nonpos
-- name    : DeGiorgi.moserPosPartWitness_restrict_grad_zero_on_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:50.730902+00:00
-- url     : https://prove2.me/theorems/60076ef9-4a32-523d-b2e0-b18ce5a38c7b
-- title:
--   De Giorgi: moser Pos Part Witness restrict grad zero on nonpos
-- statement:
--   The De Giorgi construction uses the moser Pos Part Witness restrict grad zero on nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L101-L116
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L101-L116

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserPosPartWitness_restrict_grad_zero_on_nonpos
    {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω)
    (hsub : Ω ⊆ Metric.ball (0 : E) 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      u x ≤ 0 →
        ((moserPosPartWitnessUnitBall (d := d) (u := u) hu1).restrict hΩ hsub).weakGrad x = 0 := by sorry
