-- Prove2me | Theorems.hex_c2.hex_ec.Thm_DeGiorgi_ballAverage_half_sub_ballAverage_le_campanato
-- name    : DeGiorgi.ballAverage_half_sub_ballAverage_le_campanato
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:28:25.268166+00:00
-- url     : https://prove2.me/theorems/c2ec3b1b-c363-5f94-9f09-6140723c417a
-- title:
--   De Giorgi: ball Average half sub ball Average le campanato
-- statement:
--   The De Giorgi construction uses the ball Average half sub ball Average le campanato property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L557-L578
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L557-L578

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.ballAverage_half_sub_ballAverage_le_campanato
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ R) :
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d * C * r ^ α := by sorry
