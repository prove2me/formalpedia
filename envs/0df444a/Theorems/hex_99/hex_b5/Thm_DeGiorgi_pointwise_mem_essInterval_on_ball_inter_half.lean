-- Prove2me | Theorems.hex_99.hex_b5.Thm_DeGiorgi_pointwise_mem_essInterval_on_ball_inter_half
-- name    : DeGiorgi.pointwise_mem_essInterval_on_ball_inter_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:59:14.098618+00:00
-- url     : https://prove2.me/theorems/99b50151-b58c-5e87-a222-664631d17bb2
-- title:
--   De Giorgi: pointwise mem ess Interval on ball inter half
-- statement:
--   The De Giorgi construction uses the pointwise mem ess Interval on ball inter half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L291-L308
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L291-L308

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

theorem DeGiorgi.pointwise_mem_essInterval_on_ball_inter_half
    {u v : E → ℝ} {c x : E} {r : ℝ}
    (hx_half : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (hx_ball : x ∈ Metric.ball c r)
    (hv_cont : ContinuousOn v (Metric.ball (0 : E) (1 / 2 : ℝ)))
    (hvu : v =ᵐ[μ1] u)
    (hu_bdd_below : Filter.IsBoundedUnder (· ≥ ·) (ae (ballMeasure c r)) u)
    (hu_bdd_above : Filter.IsBoundedUnder (· ≤ ·) (ae (ballMeasure c r)) u) :
    essInf u (ballMeasure c r) ≤ v x ∧ v x ≤ essSup u (ballMeasure c r) := by sorry
