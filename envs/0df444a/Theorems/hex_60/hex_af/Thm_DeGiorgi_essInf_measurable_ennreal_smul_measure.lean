-- Prove2me | Theorems.hex_60.hex_af.Thm_DeGiorgi_essInf_measurable_ennreal_smul_measure
-- name    : DeGiorgi.essInf_measurable_ennreal_smul_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:45:02.578167+00:00
-- url     : https://prove2.me/theorems/60af0dbf-d2d3-5c7d-b675-4ea6051519ac
-- title:
--   De Giorgi: ess Inf measurable ennreal smul measure
-- statement:
--   The De Giorgi construction uses the ess Inf measurable ennreal smul measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L185-L192
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L185-L192

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.essInf_measurable_ennreal_smul_measure
    {μ : Measure E} {c : ENNReal} (hc : c ≠ 0) {f : E → ℝ} (_hf : Measurable f) :
    essInf f (c • μ) = essInf f μ := by sorry
