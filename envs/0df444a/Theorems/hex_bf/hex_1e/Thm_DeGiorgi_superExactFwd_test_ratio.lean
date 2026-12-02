-- Prove2me | Theorems.hex_bf.hex_1e.Thm_DeGiorgi_superExactFwd_test_ratio
-- name    : DeGiorgi.superExactFwd_test_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:07:01.62929+00:00
-- url     : https://prove2.me/theorems/bf1e121d-92e8-5079-92b8-98f897b40963
-- title:
--   De Giorgi: super Exact Fwd test ratio
-- statement:
--   The De Giorgi construction uses the super Exact Fwd test ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1238-L1289
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1238-L1289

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

theorem DeGiorgi.superExactFwd_test_ratio
    {ε p t : ℝ} (hε : 0 < ε) (_hp : 0 < p) (hp1 : p < 1) (ht : 0 < t) :
    |superExactShiftPow ε (p - 1) t| ^ 2 /
        (-(deriv (superExactShiftReg ε (p - 1)) t)) =
      superExactShiftPow ε p t / (1 - p) := by sorry
