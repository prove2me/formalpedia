-- Prove2me | Theorems.hex_d9.hex_f9.Thm_DeGiorgi_moserExactRegTestCutoffWitness_grad
-- name    : DeGiorgi.moserExactRegTestCutoffWitness_grad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:44:38.283475+00:00
-- url     : https://prove2.me/theorems/d9f97cc0-d8bb-5666-b3ab-abf80029bd85
-- title:
--   De Giorgi: moser Exact Reg Test Cutoff Witness grad
-- statement:
--   The De Giorgi construction uses the moser Exact Reg Test Cutoff Witness grad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L357-L374
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/ExactRegularization.lean#L357-L374

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moserExactRegTestCutoffWitness_grad
    {u η : E → ℝ} {ε N p Cη : ℝ}
    (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (x : E) (i : Fin d) :
    (moserExactRegTestCutoffWitness (d := d) (u := u) (η := η) (ε := ε) (N := N) (p := p)
      (Cη := Cη) hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x i =
      2 * η x * (fderiv ℝ η x) (EuclideanSpace.single i 1) *
        moserExactRegTestPow ε N p (max (u x) 0) +
      η x ^ 2 * deriv (moserExactRegTestPow ε N p) (max (u x) 0) *
        (moserPosPartWitnessUnitBall (d := d) (u := u) hu1).weakGrad x i := by sorry
