-- Prove2me | Theorems.hex_54.hex_c7.Thm_DeGiorgi_one_sub_moserDecayAlpha_le_two_rpow_neg
-- name    : DeGiorgi.one_sub_moserDecayAlpha_le_two_rpow_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:59:02.598442+00:00
-- url     : https://prove2.me/theorems/54c792b7-4772-52ad-8b17-93c22b6c59fd
-- title:
--   De Giorgi: one sub moser Decay Alpha le two rpow neg
-- statement:
--   The De Giorgi construction uses the one sub moser Decay Alpha le two rpow neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L107-L138
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L107-L138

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

theorem DeGiorgi.one_sub_moserDecayAlpha_le_two_rpow_neg
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    1 - moserDecayAlpha A ≤ (1 / 2 : ℝ) ^ moserDecayAlpha A := by sorry
