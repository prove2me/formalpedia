-- Prove2me | Theorems.hex_58.hex_d7.Thm_DeGiorgi_moserDyadicRadius_eq_half_pow
-- name    : DeGiorgi.moserDyadicRadius_eq_half_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:47.94116+00:00
-- url     : https://prove2.me/theorems/58d716c4-411a-58fe-bf4d-9ba32322da52
-- title:
--   De Giorgi: moser Dyadic Radius eq half pow
-- statement:
--   The De Giorgi construction uses the moser Dyadic Radius eq half pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L75-L77
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L75-L77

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

theorem DeGiorgi.moserDyadicRadius_eq_half_pow (n : ℕ) :
    moserDyadicRadius n = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by sorry
