-- Prove2me | Theorems.hex_b8.hex_4f.Thm_DeGiorgi_moserLowerBound_le_decayAlpha
-- name    : DeGiorgi.moserLowerBound_le_decayAlpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:58:55.60732+00:00
-- url     : https://prove2.me/theorems/b84fce51-ae6f-5308-a0a2-1f54a18265a4
-- title:
--   De Giorgi: moser Lower Bound le decay Alpha
-- statement:
--   The De Giorgi construction uses the moser Lower Bound le decay Alpha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L93-L105
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L93-L105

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

theorem DeGiorgi.moserLowerBound_le_decayAlpha
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    Real.exp (-(C_holder_Moser d * A.1.Λ ^ ((1 : ℝ) / 2))) ≤ moserDecayAlpha A := by sorry
