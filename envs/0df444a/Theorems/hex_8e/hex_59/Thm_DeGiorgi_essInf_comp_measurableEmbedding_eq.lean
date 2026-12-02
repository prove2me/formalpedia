-- Prove2me | Theorems.hex_8e.hex_59.Thm_DeGiorgi_essInf_comp_measurableEmbedding_eq
-- name    : DeGiorgi.essInf_comp_measurableEmbedding_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:45:07.955856+00:00
-- url     : https://prove2.me/theorems/8e5993bc-6bb8-54c9-9e62-f179c290b1a8
-- title:
--   De Giorgi: ess Inf comp measurable Embedding eq
-- statement:
--   The De Giorgi construction uses the ess Inf comp measurable Embedding eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L195-L204
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L195-L204

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.essInf_comp_measurableEmbedding_eq
    {μ : Measure E} {f : E → E} (hf : MeasurableEmbedding f)
    {g : E → ℝ} (_hg : Measurable g) :
    essInf (g ∘ f) μ = essInf g (Measure.map f μ) := by sorry
