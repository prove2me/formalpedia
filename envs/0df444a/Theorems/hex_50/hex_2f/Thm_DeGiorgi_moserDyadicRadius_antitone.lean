-- Prove2me | Theorems.hex_50.hex_2f.Thm_DeGiorgi_moserDyadicRadius_antitone
-- name    : DeGiorgi.moserDyadicRadius_antitone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T01:02:12.068398+00:00
-- url     : https://prove2.me/theorems/502f70db-9adc-5566-b027-340a0231b5da
-- title:
--   De Giorgi: moser Dyadic Radius antitone
-- statement:
--   The De Giorgi construction uses the moser Dyadic Radius antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L59-L70
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/Representative.lean#L59-L70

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

theorem DeGiorgi.moserDyadicRadius_antitone
    {m n : ℕ} (hmn : m ≤ n) :
    moserDyadicRadius n ≤ moserDyadicRadius m := by sorry
