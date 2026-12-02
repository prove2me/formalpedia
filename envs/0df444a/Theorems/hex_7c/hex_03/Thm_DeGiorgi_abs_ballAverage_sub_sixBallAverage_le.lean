-- Prove2me | Theorems.hex_7c.hex_03.Thm_DeGiorgi_abs_ballAverage_sub_sixBallAverage_le
-- name    : DeGiorgi.abs_ballAverage_sub_sixBallAverage_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:15:59.315562+00:00
-- url     : https://prove2.me/theorems/7c034f61-47b6-5eae-b6bb-33c1f4bdf9fa
-- title:
--   De Giorgi: abs ball Average sub six Ball Average le
-- statement:
--   The average shift estimate: `|(u)_B - (u)_{6B}| ≤ 6^d * M`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L358-L375
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L358-L375

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.abs_ballAverage_sub_sixBallAverage_le
    {u : E → ℝ} {x₀ : E} {r M : ℝ} (hr : 0 < r)
    (hu_int : IntegrableOn u (Metric.ball x₀ (6 * r)) volume)
    (hu_bmo : (⨍ x in Metric.ball x₀ (6 * r),
      ‖u x - ⨍ y in Metric.ball x₀ (6 * r), u y ∂volume‖ ∂volume) ≤ M) :
    |⨍ x in Metric.ball x₀ r, u x ∂volume -
      ⨍ x in Metric.ball x₀ (6 * r), u x ∂volume| ≤ 6 ^ d * M := by sorry
