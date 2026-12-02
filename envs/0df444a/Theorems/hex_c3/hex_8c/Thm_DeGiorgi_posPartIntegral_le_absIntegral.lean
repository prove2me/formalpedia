-- Prove2me | Theorems.hex_c3.hex_8c.Thm_DeGiorgi_posPartIntegral_le_absIntegral
-- name    : DeGiorgi.posPartIntegral_le_absIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:52:24.880699+00:00
-- url     : https://prove2.me/theorems/c38c6c32-7980-565a-b8a1-aae031499959
-- title:
--   De Giorgi: pos Part Integral le abs Integral
-- statement:
--   The De Giorgi construction uses the pos Part Integral le abs Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L380-L394
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/LocalBounds.lean#L380-L394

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

theorem DeGiorgi.posPartIntegral_le_absIntegral
    {s : Set E} {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hu_aesm : AEStronglyMeasurable u (volume.restrict s))
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) s volume) :
    ∫ z in s, |max (u z) 0| ^ p₀ ∂volume ≤
      ∫ z in s, |u z| ^ p₀ ∂volume := by sorry
