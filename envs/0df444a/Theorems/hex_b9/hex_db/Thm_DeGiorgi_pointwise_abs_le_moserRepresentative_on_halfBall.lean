-- Prove2me | Theorems.hex_b9.hex_db.Thm_DeGiorgi_pointwise_abs_le_moserRepresentative_on_halfBall
-- name    : DeGiorgi.pointwise_abs_le_moserRepresentative_on_halfBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:41.844175+00:00
-- url     : https://prove2.me/theorems/b9dbbe2e-917a-5761-8120-ec6b18532918
-- title:
--   De Giorgi: pointwise abs le moser Representative on half Ball
-- statement:
--   The De Giorgi construction uses the pointwise abs le moser Representative on half Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L400-L459
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L400-L459

import Definitions.hex_b3.hex_f8.Def_DeGiorgi_Holder_OscillationDecay
import Definitions.hex_96.hex_22.Def_DeGiorgi_Holder_Representative
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))

theorem DeGiorgi.pointwise_abs_le_moserRepresentative_on_halfBall
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    |moserRepresentative u x| ≤ (C_holder_Moser d / 64) * moserHolderNorm A u p₀ := by sorry
