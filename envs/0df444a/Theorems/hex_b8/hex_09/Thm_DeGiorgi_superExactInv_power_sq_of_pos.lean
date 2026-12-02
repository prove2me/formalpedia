-- Prove2me | Theorems.hex_b8.hex_09.Thm_DeGiorgi_superExactInv_power_sq_of_pos
-- name    : DeGiorgi.superExactInv_power_sq_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:07:00.115221+00:00
-- url     : https://prove2.me/theorems/b809856c-f5f4-56c7-a877-c6376e102f8f
-- title:
--   De Giorgi: super Exact Inv power sq of pos
-- statement:
--   The De Giorgi construction uses the super Exact Inv power sq of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1231-L1236
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1231-L1236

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

theorem DeGiorgi.superExactInv_power_sq_of_pos
    {u : E → ℝ} {ε p : ℝ} {x : E}
    (hε : 0 < ε) (hux : 0 < u x) :
    (superExactShiftPow ε (-(p / 2)) (u x)) ^ 2 =
      superExactShiftPow ε (-p) (u x) := by sorry
