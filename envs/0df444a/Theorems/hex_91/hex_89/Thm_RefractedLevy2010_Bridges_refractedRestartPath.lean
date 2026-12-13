-- Prove2me | Theorems.hex_91.hex_89.Thm_RefractedLevy2010_Bridges_refractedRestartPath
-- name    : RefractedLevy2010.Bridges.refractedRestartPath
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:59:54.76967+00:00
-- url     : https://prove2.me/theorems/9189111e-c4a8-5dab-b408-1910bc76b9c2
-- title:
--   Shifted refracted paths solve the feedback equation from the restart reserve
-- statement:
--   Subtract the exact integral equation at restart time and translate the remaining time integral. The pathwise identity holds simultaneously at all real clock values.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.refractedRestartPath {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0,
      U (s+t) ω = U s ω + (X.X (s+t) ω-X.X s ω) -
        δ * (∫ r in (0 : ℝ)..(t : ℝ),
          if b < U (s+r.toNNReal) ω then (1 : ℝ) else 0)  := by sorry
