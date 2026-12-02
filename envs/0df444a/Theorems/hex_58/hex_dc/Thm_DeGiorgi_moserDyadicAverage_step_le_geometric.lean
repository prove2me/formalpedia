-- Prove2me | Theorems.hex_58.hex_dc.Thm_DeGiorgi_moserDyadicAverage_step_le_geometric
-- name    : DeGiorgi.moserDyadicAverage_step_le_geometric
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:31.596481+00:00
-- url     : https://prove2.me/theorems/58dc7c2a-49d8-5be4-b839-f17a42c467b4
-- title:
--   De Giorgi: moser Dyadic Average step le geometric
-- statement:
--   The De Giorgi construction uses the moser Dyadic Average step le geometric property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L134-L174
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L134-L174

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

theorem DeGiorgi.moserDyadicAverage_step_le_geometric
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p₀ : ℝ} (hp₀ : 1 < p₀)
    (hsol : IsSolution A.1 u)
    (hInt : IntegrableOn (fun z => |u z| ^ p₀) (Metric.ball (0 : E) 1) volume)
    {x : E} (hx : x ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    (n : ℕ) :
    dist (dyadicBallAverage u x (1 / 4 : ℝ) n)
        (dyadicBallAverage u x (1 / 4 : ℝ) (n + 1))
      ≤ (1 - moserDecayAlpha A) ^ n *
          ((C_holder_Moser d / 32) * moserHolderNorm A u p₀) := by sorry
