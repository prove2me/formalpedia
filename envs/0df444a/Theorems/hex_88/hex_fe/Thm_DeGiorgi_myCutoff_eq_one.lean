-- Prove2me | Theorems.hex_88.hex_fe.Thm_DeGiorgi_myCutoff_eq_one
-- name    : DeGiorgi.myCutoff_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:46:45.197151+00:00
-- url     : https://prove2.me/theorems/88fe1cac-cca7-53b5-bb85-6fe0a4bbcf48
-- title:
--   De Giorgi: my Cutoff eq one
-- statement:
--   The De Giorgi construction uses the my Cutoff eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L94-L100
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L94-L100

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

theorem DeGiorgi.myCutoff_eq_one {x₀ : E} {r R : ℝ} (hrR : r < R) {x : E}
    (hx : x ∈ Metric.ball x₀ r) : myCutoff x₀ r R x = 1 := by sorry
