-- Prove2me | Theorems.hex_82.hex_68.Thm_DeGiorgi_dyadicBallAverage_cauchy
-- name    : DeGiorgi.dyadicBallAverage_cauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:31.351153+00:00
-- url     : https://prove2.me/theorems/8268120f-3f9e-509f-91c8-9531b5d793bb
-- title:
--   De Giorgi: dyadic Ball Average cauchy
-- statement:
--   The De Giorgi construction uses the dyadic Ball Average cauchy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L490-L502
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L490-L502

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.dyadicBallAverage_cauchy
    {u : E → ℝ} {x₀ x : E} {R α C ρ : ℝ}
    (hα : 0 < α)
    (hcamp : HasCampanatoBound u x₀ R α C)
    (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : Metric.ball x ρ ⊆ Metric.ball x₀ R) :
    CauchySeq (dyadicBallAverage u x ρ) := by sorry
