-- Prove2me | Theorems.hex_9b.hex_b3.Thm_DeGiorgi_moserDyadicRadius_le_quarter
-- name    : DeGiorgi.moserDyadicRadius_le_quarter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:35.963165+00:00
-- url     : https://prove2.me/theorems/9bb377f2-13ad-5dfd-b674-6ad10fdda807
-- title:
--   De Giorgi: moser Dyadic Radius le quarter
-- statement:
--   The De Giorgi construction uses the moser Dyadic Radius le quarter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L64-L67
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L64-L67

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

theorem DeGiorgi.moserDyadicRadius_le_quarter (n : ℕ) :
    moserDyadicRadius n ≤ (1 / 4 : ℝ) := by sorry
