-- Prove2me | Theorems.hex_a2.hex_0a.Thm_DeGiorgi_HasCampanatoBound_campanatoSeminorm_le
-- name    : DeGiorgi.HasCampanatoBound.campanatoSeminorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:10.371552+00:00
-- url     : https://prove2.me/theorems/a20a98df-c552-572d-a127-17a59068db63
-- title:
--   Has Campanato Bound: campanato Seminorm le
-- statement:
--   The Has Campanato Bound construction uses the campanato Seminorm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L88-L102
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L88-L102

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.HasCampanatoBound.campanatoSeminorm_le
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (hR : 0 < R) :
    campanatoSeminorm u x₀ R α ≤ C := by sorry
