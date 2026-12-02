-- Prove2me | Theorems.hex_6d.hex_3b.Thm_DeGiorgi_regInvPow_zero
-- name    : DeGiorgi.regInvPow_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:19.771582+00:00
-- url     : https://prove2.me/theorems/6d3b447f-6af9-5068-8827-b04611c1a8fa
-- title:
--   De Giorgi: reg Inv Pow zero
-- statement:
--   The De Giorgi construction uses the reg Inv Pow zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L358-L359
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L358-L359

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

theorem DeGiorgi.regInvPow_zero {ε p : ℝ} (hε : 0 < ε) : regInvPow ε p 0 = 0 := by sorry
