-- Prove2me | Theorems.hex_6b.hex_b7.Thm_DeGiorgi_moserDecayAlpha_pos
-- name    : DeGiorgi.moserDecayAlpha_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:57:43.261149+00:00
-- url     : https://prove2.me/theorems/6bb73c3d-7ed5-5514-bf43-570379399776
-- title:
--   De Giorgi: moser Decay Alpha pos
-- statement:
--   The De Giorgi construction uses the moser Decay Alpha pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L76-L80
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L76-L80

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

theorem DeGiorgi.moserDecayAlpha_pos
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    0 < moserDecayAlpha A := by sorry
