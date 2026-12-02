-- Prove2me | Theorems.hex_99.hex_62.Thm_DeGiorgi_dyadicBallAverageLimit_holder_large
-- name    : DeGiorgi.dyadicBallAverageLimit_holder_large
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:40.112451+00:00
-- url     : https://prove2.me/theorems/9962e28e-d671-539a-99c5-4ff192ee076f
-- title:
--   De Giorgi: dyadic Ball Average Limit holder large
-- statement:
--   The De Giorgi construction uses the dyadic Ball Average Limit holder large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L855-L1022
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L855-L1022

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.dyadicBallAverageLimit_holder_large
    {u : E → ℝ} {x₀ : E} {R α C_camp : ℝ}
    (hα : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R)
    (hcamp : HasCampanatoBound u x₀ R α C_camp)
    {x y : E}
    (hx : x ∈ Metric.ball x₀ (R / 2))
    (hy : y ∈ Metric.ball x₀ (R / 2))
    (hlarge : R / 2 ≤ ‖x - y‖) :
    |dyadicBallAverageLimit u x (R / 2) - dyadicBallAverageLimit u y (R / 2)|
      ≤ C_campanato_holder d α * C_camp * ‖x - y‖ ^ α := by sorry
