-- Prove2me | Theorems.hex_d6.hex_f4.Thm_DeGiorgi_ball_half_subset_unitBall
-- name    : DeGiorgi.ball_half_subset_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:53.191356+00:00
-- url     : https://prove2.me/theorems/d6f40fc9-1717-5856-b412-902db9eb4407
-- title:
--   De Giorgi: ball half subset unit Ball
-- statement:
--   The De Giorgi construction uses the ball half subset unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L129-L139
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L129-L139

import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Topology.Order.Lattice
import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]

theorem DeGiorgi.ball_half_subset_unitBall
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    Metric.ball x (1 / 2 : ℝ) ⊆ Metric.ball (0 : E) 1 := by sorry
