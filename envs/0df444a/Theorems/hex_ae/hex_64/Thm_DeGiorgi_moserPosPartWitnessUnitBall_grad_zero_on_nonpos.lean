-- Prove2me | Theorems.hex_ae.hex_64.Thm_DeGiorgi_moserPosPartWitnessUnitBall_grad_zero_on_nonpos
-- name    : DeGiorgi.moserPosPartWitnessUnitBall_grad_zero_on_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:43:01.463217+00:00
-- url     : https://prove2.me/theorems/ae643819-5162-5226-ac90-40d00fa31157
-- title:
--   De Giorgi: moser Pos Part Witness Unit Ball grad zero on nonpos
-- statement:
--   The De Giorgi construction uses the moser Pos Part Witness Unit Ball grad zero on nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L63-L81
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L63-L81

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserPosPartWitnessUnitBall_grad_zero_on_nonpos
    {u : E → ℝ}
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) 1)),
      u x ≤ 0 →
        (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x = 0 := by sorry
