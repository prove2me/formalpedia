-- Prove2me | Theorems.hex_80.hex_dd.Thm_DeGiorgi_superExactFwd_boundTerm_pointwise
-- name    : DeGiorgi.superExactFwd_boundTerm_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:07:52.697152+00:00
-- url     : https://prove2.me/theorems/80dda427-50a4-57e9-94a3-007472959c82
-- title:
--   De Giorgi: super Exact Fwd bound Term pointwise
-- statement:
--   The De Giorgi construction uses the super Exact Fwd bound Term pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1497-L1524
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1497-L1524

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
omit [NeZero d]

theorem DeGiorgi.superExactFwd_boundTerm_pointwise
    {u η : E → ℝ} {ε p Cη : ℝ} {x : E}
    (hε : 0 < ε) (hp : 0 < p) (hp1 : p < 1)
    (hCη_nonneg : 0 ≤ Cη)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hux : 0 < u x) :
    ‖fderiv ℝ η x‖ ^ 2 *
        (|superExactShiftPow ε (p - 1) (u x)| ^ 2 /
          (-(deriv (superExactShiftReg ε (p - 1)) (u x)))) ≤
      (Cη ^ 2 / (1 - p)) * superExactShiftPow ε p (u x) := by sorry
