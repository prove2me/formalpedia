-- Prove2me | Theorems.hex_58.hex_e3.Thm_DeGiorgi_hasCampanatoBound_of_ballSubset
-- name    : DeGiorgi.hasCampanatoBound_of_ballSubset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:23.003151+00:00
-- url     : https://prove2.me/theorems/58e3a957-2114-5061-b27e-388ea7af10cd
-- title:
--   De Giorgi: has Campanato Bound of ball Subset
-- statement:
--   The De Giorgi construction uses the has Campanato Bound of ball Subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L179-L190
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L179-L190

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.hasCampanatoBound_of_ballSubset
    {u : E → ℝ} {x₀ : E} {R α C : ℝ}
    (hcamp : HasCampanatoBound u x₀ R α C)
    {x : E} {r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hsub : Metric.ball x r ⊆ Metric.ball x₀ R) :
    IntegrableOn u (Metric.ball x r) volume ∧
      r⁻¹ ^ α *
          ⨍ z in Metric.ball x r,
            |u z - ⨍ w in Metric.ball x r, u w| ∂volume
        ≤ C := by sorry
