-- Prove2me | Theorems.hex_af.hex_a1.Thm_DeGiorgi_indicator_bmo_bound
-- name    : DeGiorgi.indicator_bmo_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:12:19.081348+00:00
-- url     : https://prove2.me/theorems/afa14117-2200-5630-be5a-6184e3539439
-- title:
--   De Giorgi: indicator bmo bound
-- statement:
--   On balls staying inside `Metric.ball x₀ r`, the zero extension agrees with `u`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L235-L263
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/BMO.lean#L235-L263

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.indicator_bmo_bound
    {u : E → ℝ} {x₀ : E} {r M : ℝ}
    (hu_bmo : ∀ (z : E) (s : ℝ), 0 < s → Metric.closedBall z s ⊆ Metric.ball x₀ r →
      (⨍ x in Metric.ball z s, ‖u x - ⨍ y in Metric.ball z s, u y ∂volume‖ ∂volume) ≤ M)
    (z : E) (s : ℝ) (hs : 0 < s) (hzs : Metric.closedBall z s ⊆ Metric.ball x₀ r) :
    (⨍ x in Metric.ball z s,
      ‖(Metric.ball x₀ r).indicator u x -
        ⨍ y in Metric.ball z s, (Metric.ball x₀ r).indicator u y ∂volume‖ ∂volume) ≤
      M := by sorry
