-- Prove2me | Theorems.hex_cc.hex_6a.Thm_DeGiorgi_moserDyadicRadius_succ
-- name    : DeGiorgi.moserDyadicRadius_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:45.520591+00:00
-- url     : https://prove2.me/theorems/cc6a3996-dce3-53e5-b86e-a4bd6102b170
-- title:
--   De Giorgi: moser Dyadic Radius succ
-- statement:
--   The De Giorgi construction uses the moser Dyadic Radius succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L69-L73
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L69-L73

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

theorem DeGiorgi.moserDyadicRadius_succ (n : ℕ) :
    moserDyadicRadius (n + 1) = moserDyadicRadius n / 2 := by sorry
