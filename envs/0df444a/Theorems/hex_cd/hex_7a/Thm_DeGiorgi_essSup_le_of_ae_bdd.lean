-- Prove2me | Theorems.hex_cd.hex_7a.Thm_DeGiorgi_essSup_le_of_ae_bdd
-- name    : DeGiorgi.essSup_le_of_ae_bdd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:44:41.973066+00:00
-- url     : https://prove2.me/theorems/cd7a9a30-dec9-51a1-8a15-84f35fb48bfe
-- title:
--   De Giorgi: ess Sup le of ae bdd
-- statement:
--   The De Giorgi construction uses the ess Sup le of ae bdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L69-L96
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Support/MeasureBounds.lean#L69-L96

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]

theorem DeGiorgi.essSup_le_of_ae_bdd
    {μ : Measure E} (hμ : μ ≠ 0)
    {u : E → ℝ} {K C : ℝ}
    (hlow : ∀ᵐ x ∂ μ, K ≤ u x)
    (hupp : ∀ᵐ x ∂ μ, u x ≤ C) :
    essSup u μ ≤ C := by sorry
