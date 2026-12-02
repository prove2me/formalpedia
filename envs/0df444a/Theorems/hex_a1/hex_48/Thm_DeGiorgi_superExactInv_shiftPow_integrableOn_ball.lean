-- Prove2me | Theorems.hex_a1.hex_48.Thm_DeGiorgi_superExactInv_shiftPow_integrableOn_ball
-- name    : DeGiorgi.superExactInv_shiftPow_integrableOn_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:17.47875+00:00
-- url     : https://prove2.me/theorems/a148f9e5-ab2b-55ff-844b-cc1d767e5815
-- title:
--   De Giorgi: super Exact Inv shift Pow integrable On ball
-- statement:
--   The De Giorgi construction uses the super Exact Inv shift Pow integrable On ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1395-L1417
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1395-L1417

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

theorem DeGiorgi.superExactInv_shiftPow_integrableOn_ball
    {u : E → ℝ} {ε p s : ℝ}
    (hε : 0 < ε) (hp : 0 ≤ p) (_hs : 0 < s)
    (hu : MemW1pWitness 2 u (Metric.ball (0 : E) s)) :
    IntegrableOn (fun x => superExactShiftPow ε (-p) (u x))
      (Metric.ball (0 : E) s) volume := by sorry
