-- Prove2me | Theorems.hex_d2.hex_91.Thm_DeGiorgi_CampanatoBall_radius_le
-- name    : DeGiorgi.CampanatoBall.radius_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:27:24.986262+00:00
-- url     : https://prove2.me/theorems/d29144bc-72b8-5061-bf71-4868d42ee332
-- title:
--   Campanato Ball: radius le
-- statement:
--   The Campanato Ball construction uses the radius le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L35-L35
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L35-L35

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.CampanatoBall

theorem DeGiorgi.CampanatoBall.radius_le {x₀ : E} {R : ℝ} (b : CampanatoBall x₀ R) : b.radius ≤ R := by sorry
