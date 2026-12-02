-- Prove2me | Theorems.hex_b3.hex_4d.Thm_DeGiorgi_ae_lower_of_ae_abs_le
-- name    : DeGiorgi.ae_lower_of_ae_abs_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:58:03.324519+00:00
-- url     : https://prove2.me/theorems/b34d282f-ea85-5100-893f-c7d67fc32ecf
-- title:
--   De Giorgi: ae lower of ae abs le
-- statement:
--   The De Giorgi construction uses the ae lower of ae abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L372-L376
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Holder/OscillationDecay.lean#L372-L376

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
omit [NeZero d]

theorem DeGiorgi.ae_lower_of_ae_abs_le {μ : Measure E} {u : E → ℝ} {K : ℝ}
    (hu_bound : ∀ᵐ z ∂ μ, |u z| ≤ K) :
    ∀ᵐ z ∂ μ, -K ≤ u z := by sorry
