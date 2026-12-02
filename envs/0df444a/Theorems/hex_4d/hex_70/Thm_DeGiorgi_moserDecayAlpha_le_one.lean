-- Prove2me | Theorems.hex_4d.hex_70.Thm_DeGiorgi_moserDecayAlpha_le_one
-- name    : DeGiorgi.moserDecayAlpha_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:57:42.849381+00:00
-- url     : https://prove2.me/theorems/4d70b3ff-48d3-55b8-af8b-2094985a7f40
-- title:
--   De Giorgi: moser Decay Alpha le one
-- statement:
--   The De Giorgi construction uses the moser Decay Alpha le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L82-L91
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L82-L91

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

theorem DeGiorgi.moserDecayAlpha_le_one
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    moserDecayAlpha A ≤ 1 := by sorry
