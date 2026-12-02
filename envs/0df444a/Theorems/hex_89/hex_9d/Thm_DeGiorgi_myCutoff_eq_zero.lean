-- Prove2me | Theorems.hex_89.hex_9d.Thm_DeGiorgi_myCutoff_eq_zero
-- name    : DeGiorgi.myCutoff_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:47:04.833243+00:00
-- url     : https://prove2.me/theorems/899d4322-71c3-59ce-9e8f-33f09128e65f
-- title:
--   De Giorgi: my Cutoff eq zero
-- statement:
--   The De Giorgi construction uses the my Cutoff eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L103-L112
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L103-L112

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Definitions.hex_4d.hex_41.Def_DeGiorgi_UnitBallApproximationCore_Profiles
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.myCutoff_eq_zero {x₀ : E} {r R : ℝ} (hrR : r < R) {x : E}
    (hx : x ∉ Metric.closedBall x₀ R) : myCutoff x₀ r R x = 0 := by sorry
