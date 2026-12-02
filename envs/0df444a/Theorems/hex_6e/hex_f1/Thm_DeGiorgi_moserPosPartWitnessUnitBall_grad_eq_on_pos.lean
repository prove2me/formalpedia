-- Prove2me | Theorems.hex_6e.hex_f1.Thm_DeGiorgi_moserPosPartWitnessUnitBall_grad_eq_on_pos
-- name    : DeGiorgi.moserPosPartWitnessUnitBall_grad_eq_on_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:42:57.632512+00:00
-- url     : https://prove2.me/theorems/6ef1e62c-7c0e-5fc9-9266-1eb052ccd7db
-- title:
--   De Giorgi: moser Pos Part Witness Unit Ball grad eq on pos
-- statement:
--   The De Giorgi construction uses the moser Pos Part Witness Unit Ball grad eq on pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L40-L61
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L40-L61

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserPosPartWitnessUnitBall_grad_eq_on_pos
    {u : E → ℝ}
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) 1)),
      0 < u x →
        (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x = hu1.weakGrad x := by sorry
