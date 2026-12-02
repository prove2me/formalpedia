-- Prove2me | Theorems.hex_9e.hex_0a.Thm_DeGiorgi_le_essInf_real_of_ae_le
-- name    : DeGiorgi.le_essInf_real_of_ae_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:27.723526+00:00
-- url     : https://prove2.me/theorems/9e0a15a5-b64c-5c0b-b277-43fdba9e224f
-- title:
--   De Giorgi: le ess Inf real of ae le
-- statement:
--   The De Giorgi construction uses the le ess Inf real of ae le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L22-L57
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L22-L57

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.le_essInf_real_of_ae_le
    {μ : Measure E} (hμ : μ ≠ 0) {u : E → ℝ} {c : ℝ}
    (hlow : ∀ᵐ x ∂μ, c ≤ u x) :
    c ≤ essInf u μ := by sorry
