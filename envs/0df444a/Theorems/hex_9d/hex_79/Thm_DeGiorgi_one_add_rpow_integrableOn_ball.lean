-- Prove2me | Theorems.hex_9d.hex_79.Thm_DeGiorgi_one_add_rpow_integrableOn_ball
-- name    : DeGiorgi.one_add_rpow_integrableOn_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:53.679552+00:00
-- url     : https://prove2.me/theorems/9d797136-e199-5d1c-a4cd-e1550d06a70b
-- title:
--   De Giorgi: one add rpow integrable On ball
-- statement:
--   The De Giorgi construction uses the one add rpow integrable On ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L350-L360
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L350-L360

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]

theorem DeGiorgi.one_add_rpow_integrableOn_ball
    {u : E → ℝ} {p s : ℝ}
    (_hs : 0 < s)
    (hpInt : IntegrableOn (fun x => |u x| ^ p) (Metric.ball (0 : E) s) volume) :
    IntegrableOn (fun x => 1 + |u x| ^ p) (Metric.ball (0 : E) s) volume := by sorry
