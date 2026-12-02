-- Prove2me | Theorems.hex_a9.hex_a4.Thm_DeGiorgi_superExactInv_test_ratio
-- name    : DeGiorgi.superExactInv_test_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:42.280155+00:00
-- url     : https://prove2.me/theorems/a9a4ff76-2993-5542-acd5-f43c76060a78
-- title:
--   De Giorgi: super Exact Inv test ratio
-- statement:
--   The De Giorgi construction uses the super Exact Inv test ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1105-L1152
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1105-L1152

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

theorem DeGiorgi.superExactInv_test_ratio
    {ε p t : ℝ} (hε : 0 < ε) (hp : 0 < p) (ht : 0 < t) :
    |superExactShiftPow ε (-(1 + p)) t| ^ 2 /
        (-(deriv (superExactShiftReg ε (-(1 + p))) t)) =
      (ε + t) ^ (-p) / (1 + p) := by sorry
