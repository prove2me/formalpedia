-- Prove2me | Theorems.hex_71.hex_4e.Thm_DeGiorgi_pointwise_abs_le_moserHolderNorm_on_halfBall
-- name    : DeGiorgi.pointwise_abs_le_moserHolderNorm_on_halfBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:59:21.957423+00:00
-- url     : https://prove2.me/theorems/714e7600-8734-5b65-95cd-40c576bc7882
-- title:
--   De Giorgi: pointwise abs le moser Holder Norm on half Ball
-- statement:
--   The De Giorgi construction uses the pointwise abs le moser Holder Norm on half Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L310-L348
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L310-L348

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

theorem DeGiorgi.pointwise_abs_le_moserHolderNorm_on_halfBall
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u v : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    (hvu : v =ᵐ[μ1] u)
    (hv_cont : ContinuousOn v (Metric.ball (0 : E) (1 / 2 : ℝ)))
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    |v x| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by sorry
