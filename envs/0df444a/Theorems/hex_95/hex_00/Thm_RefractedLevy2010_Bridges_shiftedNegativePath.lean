-- Prove2me | Theorems.hex_95.hex_00.Thm_RefractedLevy2010_Bridges_shiftedNegativePath
-- name    : RefractedLevy2010.Bridges.shiftedNegativePath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:44:03.316092+00:00
-- url     : https://prove2.me/theorems/9500d265-0021-53c8-a1eb-230f97f584f6
-- title:
--   Shifted increments stay in the admissible negative-jump path space
-- statement:
--   Translation and recentering preserve càdlàg paths, the origin condition and nonpositive jumps.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedNegativePath {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (s : ℝ≥0) (ω : Ω) :
    let z (t : ℝ≥0) := X.X (s+t) ω-X.X s ω
    z 0 = 0 ∧ (∀ t, ContinuousWithinAt z (Ici t) t) ∧
      (∀ t > 0, ∃ l, Tendsto z (𝓝[<] t) (𝓝 l)) ∧
      ∀ t l, 0 < t → Tendsto z (𝓝[<] t) (𝓝 l) → z t ≤ l  := by sorry
