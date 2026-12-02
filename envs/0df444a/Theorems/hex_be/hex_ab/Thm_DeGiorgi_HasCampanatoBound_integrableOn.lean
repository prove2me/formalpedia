-- Prove2me | Theorems.hex_be.hex_ab.Thm_DeGiorgi_HasCampanatoBound_integrableOn
-- name    : DeGiorgi.HasCampanatoBound.integrableOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:08.216677+00:00
-- url     : https://prove2.me/theorems/beabe125-119b-5f24-8038-e9e61389d722
-- title:
--   Has Campanato Bound: integrable On
-- statement:
--   The Has Campanato Bound construction uses the integrable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L76-L80
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L76-L80

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.HasCampanatoBound.integrableOn
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C) (b : CampanatoBall x₀ R) :
    IntegrableOn u (Metric.ball (CampanatoBall.center b) (CampanatoBall.radius b)) volume := by sorry
