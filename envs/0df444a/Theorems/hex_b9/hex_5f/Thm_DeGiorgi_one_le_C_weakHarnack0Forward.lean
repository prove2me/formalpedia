-- Prove2me | Theorems.hex_b9.hex_5f.Thm_DeGiorgi_one_le_C_weakHarnack0Forward
-- name    : DeGiorgi.one_le_C_weakHarnack0Forward
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:07:55.719437+00:00
-- url     : https://prove2.me/theorems/b95f4efa-9f88-5c08-9382-8712a04c9864
-- title:
--   De Giorgi: one le C weak Harnack0 Forward
-- statement:
--   The De Giorgi construction uses the one le C weak Harnack0 Forward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L52-L67
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L52-L67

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

theorem DeGiorgi.one_le_C_weakHarnack0Forward
    (hd : 2 < (d : ℝ)) :
    1 ≤ C_weakHarnack0Forward (d := d) hd := by sorry
