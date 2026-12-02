-- Prove2me | Theorems.hex_aa.hex_43.Thm_DeGiorgi_moser_oscillation_decay_on_ball
-- name    : DeGiorgi.moser_oscillation_decay_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:58:45.053191+00:00
-- url     : https://prove2.me/theorems/aa439d6c-29a1-592c-9355-c1be43e3ed60
-- title:
--   De Giorgi: moser oscillation decay on ball
-- statement:
--   The De Giorgi construction uses the moser oscillation decay on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L498-L676
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L498-L676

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

theorem DeGiorgi.moser_oscillation_decay_on_ball
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hsol : IsSolution A.1 u)
    {c : E} (hc : c ∈ Metric.ball (0 : E) (1 / 2 : ℝ))
    {r : ℝ} (hr : 0 < r) (hrq : r ≤ (1 / 4 : ℝ))
    (K : ℝ)
    (hu_bound : ∀ᵐ z ∂ ballMeasure c r, |u z| ≤ K) :
    essSup u (ballMeasure c (r / 2 : ℝ)) - essInf u (ballMeasure c (r / 2 : ℝ)) ≤
      (1 - moserDecayAlpha A) *
        (essSup u (ballMeasure c r) - essInf u (ballMeasure c r)) := by sorry
