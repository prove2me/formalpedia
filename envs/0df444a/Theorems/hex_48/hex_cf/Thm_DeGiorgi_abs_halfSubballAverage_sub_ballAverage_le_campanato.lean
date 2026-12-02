-- Prove2me | Theorems.hex_48.hex_cf.Thm_DeGiorgi_abs_halfSubballAverage_sub_ballAverage_le_campanato
-- name    : DeGiorgi.abs_halfSubballAverage_sub_ballAverage_le_campanato
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:34.496435+00:00
-- url     : https://prove2.me/theorems/48cf002e-b533-52b6-973a-b7cf55bc63cf
-- title:
--   De Giorgi: abs half Subball Average sub ball Average le campanato
-- statement:
--   The De Giorgi construction uses the abs half Subball Average sub ball Average le campanato property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L534-L555
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L534-L555

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.abs_halfSubballAverage_sub_ballAverage_le_campanato
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hR : 0 < R) (hcamp : HasCampanatoBound u x₀ R α C)
    {c : E} (hsub : Metric.ball c (R / 2) ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball c (R / 2), u z ∂volume - ⨍ z in Metric.ball x₀ R, u z ∂volume|
      ≤ (2 : ℝ) ^ d * C * R ^ α := by sorry
