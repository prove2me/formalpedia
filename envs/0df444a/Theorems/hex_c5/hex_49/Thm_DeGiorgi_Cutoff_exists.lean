-- Prove2me | Theorems.hex_c5.hex_49.Thm_DeGiorgi_Cutoff_exists
-- name    : DeGiorgi.Cutoff.exists
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:47:22.669308+00:00
-- url     : https://prove2.me/theorems/c549b7de-822b-59c0-b2a2-74fb1fe2ac60
-- title:
--   Cutoff: exists
-- statement:
--   The Cutoff construction uses the exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L199-L207
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L199-L207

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

theorem DeGiorgi.Cutoff.exists (x₀ : E) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ _η : Cutoff x₀ r R, True := by sorry
