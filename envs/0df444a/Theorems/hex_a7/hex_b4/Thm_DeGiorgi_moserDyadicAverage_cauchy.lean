-- Prove2me | Theorems.hex_a7.hex_b4.Thm_DeGiorgi_moserDyadicAverage_cauchy
-- name    : DeGiorgi.moserDyadicAverage_cauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:32.605168+00:00
-- url     : https://prove2.me/theorems/a7b4e823-2c2b-53bf-8e82-b2144d610d52
-- title:
--   De Giorgi: moser Dyadic Average cauchy
-- statement:
--   The De Giorgi construction uses the moser Dyadic Average cauchy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L176-L195
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L176-L195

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

theorem DeGiorgi.moserDyadicAverage_cauchy
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ)) :
    CauchySeq (dyadicBallAverage u x (1 / 4 : ℝ)) := by sorry
