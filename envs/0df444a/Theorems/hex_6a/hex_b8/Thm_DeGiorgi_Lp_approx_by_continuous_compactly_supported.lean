-- Prove2me | Theorems.hex_6a.hex_b8.Thm_DeGiorgi_Lp_approx_by_continuous_compactly_supported
-- name    : DeGiorgi.Lp_approx_by_continuous_compactly_supported
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:47:23.380336+00:00
-- url     : https://prove2.me/theorems/6ab811e5-b86f-54a6-88fc-c8b12465d3b5
-- title:
--   De Giorgi: Lp approx by continuous compactly supported
-- statement:
--   The De Giorgi construction uses the Lp approx by continuous compactly supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L210-L229
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Profiles.lean#L210-L229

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

theorem DeGiorgi.Lp_approx_by_continuous_compactly_supported
    {f : E → ℝ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    (hf : MemLp f p volume)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g : E → ℝ, Continuous g ∧ HasCompactSupport g ∧
      eLpNorm (f - g) p volume < δ := by sorry
