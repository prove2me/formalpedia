-- Prove2me | Theorems.hex_77.hex_f8.Thm_DeGiorgi_closedBall_ae_eq_ball_of_pos
-- name    : DeGiorgi.closedBall_ae_eq_ball_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:15.395393+00:00
-- url     : https://prove2.me/theorems/77f8d237-eb4a-59ef-bba7-87faae60c87c
-- title:
--   De Giorgi: closed Ball ae eq ball of pos
-- statement:
--   The De Giorgi construction uses the closed Ball ae eq ball of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L115-L133
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L115-L133

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.closedBall_ae_eq_ball_of_pos (x : E) {r : ℝ} (hr : 0 < r) :
    Metric.closedBall x r =ᵐ[volume] Metric.ball x r := by sorry
