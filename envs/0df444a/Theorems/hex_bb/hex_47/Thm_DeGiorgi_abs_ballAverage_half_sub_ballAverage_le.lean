-- Prove2me | Theorems.hex_bb.hex_47.Thm_DeGiorgi_abs_ballAverage_half_sub_ballAverage_le
-- name    : DeGiorgi.abs_ballAverage_half_sub_ballAverage_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:15:51.464177+00:00
-- url     : https://prove2.me/theorems/bb475c94-9096-55b5-a8ba-666560117c5a
-- title:
--   De Giorgi: abs ball Average half sub ball Average le
-- statement:
--   The De Giorgi construction uses the abs ball Average half sub ball Average le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L206-L281
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L206-L281

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.abs_ballAverage_half_sub_ballAverage_le
    {u : E → ℝ} {x : E} {r : ℝ}
    (hr : 0 < r)
    (hu_int : IntegrableOn u (Metric.ball x r) volume) :
    |⨍ z in Metric.ball x (r / 2), u z ∂volume - ⨍ z in Metric.ball x r, u z ∂volume|
      ≤ (2 : ℝ) ^ d *
        ⨍ z in Metric.ball x r, |u z - ⨍ w in Metric.ball x r, u w| ∂volume := by sorry
