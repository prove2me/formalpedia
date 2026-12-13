-- Prove2me | Theorems.hex_bc.hex_2f.Thm_RefractedLevy2010_Bridges_upperAtThresholdBandClocks
-- name    : RefractedLevy2010.Bridges.upperAtThresholdBandClocks
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:01:31.670109+00:00
-- url     : https://prove2.me/theorems/bc2fd134-ac32-53b4-a7d7-72de7b83b3a0
-- title:
--   Classical and refracted band clocks agree at the refraction boundary
-- statement:
--   Below and up to the first strict upper passage at the threshold, the actual driver values agree, so the minimum of the two exit clocks agrees.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.upperAtThresholdBandClocks {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ a x : ℝ) (hδ : 0 ≤ δ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ a x U) :
    let Y := baseProcess X x
    ∀ᵐ ω ∂P, upper U a ω = upper Y a ω ∧
      min (lower U 0 ω) (upper U a ω) = min (lower Y 0 ω) (upper Y a ω) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ upper U a ω → U t ω = Y t ω  := by sorry
