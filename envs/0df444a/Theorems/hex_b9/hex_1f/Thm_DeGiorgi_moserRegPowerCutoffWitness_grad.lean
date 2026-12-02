-- Prove2me | Theorems.hex_b9.hex_1f.Thm_DeGiorgi_moserRegPowerCutoffWitness_grad
-- name    : DeGiorgi.moserRegPowerCutoffWitness_grad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:46:01.334506+00:00
-- url     : https://prove2.me/theorems/b91f29f0-6fc7-50f0-bc8c-b500c7dc6559
-- title:
--   De Giorgi: moser Reg Power Cutoff Witness grad
-- statement:
--   The gradient of `moserRegPowerCutoffWitness` decomposes as η · (chain rule) + (product rule).
--   This is the analogue of `deGiorgiCutoffTestWitnessWeighted_grad` from Chapter 05.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L165-L185
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/RegularizedWitnesses.lean#L165-L185

import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Definitions.hex_ac.hex_45.Def_DeGiorgi_MoserIteration_CutoffPrep_RegularizedWitnesses
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 400000

theorem DeGiorgi.moserRegPowerCutoffWitness_grad
    {u η : E → ℝ} {s ε N p Cη : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hε : 0 < ε) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (x : E) (i : Fin d) :
    (moserRegPowerCutoffWitness (d := d) (p := p)
      hs hs1 hε hN hu1 hη hη_bound hη_grad_bound).weakGrad x i =
      η x * (moserRegClippedPosPartWitness (d := d) (u := u) (p := p)
        hs hs1 hε hN hu1).weakGrad x i +
      (fderiv ℝ η x) (EuclideanSpace.single i 1) *
        moserRegPow ε N p (min (max (u x) 0) N) := by sorry
