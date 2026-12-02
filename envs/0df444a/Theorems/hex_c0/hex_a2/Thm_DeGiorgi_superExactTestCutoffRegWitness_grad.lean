-- Prove2me | Theorems.hex_c0.hex_a2.Thm_DeGiorgi_superExactTestCutoffRegWitness_grad
-- name    : DeGiorgi.superExactTestCutoffRegWitness_grad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:29.033528+00:00
-- url     : https://prove2.me/theorems/c0a2d0ac-d808-5671-8be8-3be1469ecb1f
-- title:
--   De Giorgi: super Exact Test Cutoff Reg Witness grad
-- statement:
--   The De Giorgi construction uses the super Exact Test Cutoff Reg Witness grad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L719-L735
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L719-L735

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.superExactTestCutoffRegWitness_grad
    {u η : E → ℝ} {ε a Cη : ℝ}
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (x : E) (i : Fin d) :
    (superExactTestCutoffRegWitness (d := d) (u := u) (η := η) (ε := ε) (a := a)
      (Cη := Cη) hε ha hu1 hη hη_bound hη_grad_bound).weakGrad x i =
      2 * η x * (fderiv ℝ η x) (EuclideanSpace.single i 1) *
        superExactShiftReg ε a (u x) +
      η x ^ 2 * deriv (superExactShiftReg ε a) (u x) * hu1.weakGrad x i := by sorry
