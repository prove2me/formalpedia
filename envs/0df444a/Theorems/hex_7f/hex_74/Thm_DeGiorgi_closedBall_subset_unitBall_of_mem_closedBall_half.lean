-- Prove2me | Theorems.hex_7f.hex_74.Thm_DeGiorgi_closedBall_subset_unitBall_of_mem_closedBall_half
-- name    : DeGiorgi.closedBall_subset_unitBall_of_mem_closedBall_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:57:43.39482+00:00
-- url     : https://prove2.me/theorems/7f744887-4728-5e90-bce1-2ce2e500a160
-- title:
--   De Giorgi: closed Ball subset unit Ball of mem closed Ball half
-- statement:
--   The De Giorgi construction uses the closed Ball subset unit Ball of mem closed Ball half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L149-L163
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L149-L163

import Definitions.hex_2c.hex_e2.Def_DeGiorgi_Holder_LocalBounds
import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
omit [NeZero d]

theorem DeGiorgi.closedBall_subset_unitBall_of_mem_closedBall_half
    {c : E} (hc : c ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (_hr_nonneg : 0 ≤ r) (hr_quarter : r ≤ (1 / 4 : ℝ)) :
    Metric.closedBall c r ⊆ Metric.ball (0 : E) 1 := by sorry
