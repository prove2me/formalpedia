-- Prove2me | Theorems.hex_55.hex_c9.Thm_DeGiorgi_superExactInv_test_ratio_of_pos
-- name    : DeGiorgi.superExactInv_test_ratio_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:43.064153+00:00
-- url     : https://prove2.me/theorems/55c9a9ea-8009-5ec0-bf8f-dd14e75cd0ef
-- title:
--   De Giorgi: super Exact Inv test ratio of pos
-- statement:
--   The De Giorgi construction uses the super Exact Inv test ratio of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1155-L1167
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1155-L1167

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

theorem DeGiorgi.superExactInv_test_ratio_of_pos
    {u : E → ℝ} {ε p : ℝ} {x : E}
    (hε : 0 < ε) (hp : 0 < p) (hux : 0 < u x) :
    |superExactShiftPow ε (-(1 + p)) (u x)| ^ 2 /
        (-(deriv (superExactShiftReg ε (-(1 + p))) (u x))) =
      superExactShiftPow ε (-p) (u x) / (1 + p) := by sorry
