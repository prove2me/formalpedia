-- Prove2me | Theorems.hex_4e.hex_4a.Thm_RefractedLevy2010_Bridges_commonLawStrongApproximation
-- name    : RefractedLevy2010.Bridges.commonLawStrongApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:55:06.025154+00:00
-- url     : https://prove2.me/theorems/4e4ade23-b73a-5cf0-ad64-e24f58f87600
-- title:
--   Common-space bounded-variation approximation of a spectrally negative Lévy driver
-- statement:
--   Construct a Lévy driver with the identical full path law and exponent on a common probability space with bounded-variation spectrally negative approximants. The divergent approximation drift exceeds the fixed positive refraction rate, and the actual driver paths converge uniformly on compact intervals almost surely. Each driver is carried by its own complete, right-continuous filtration on that space.
-- source:
--   Kyprianou and Loeffen (2010), Definition 11, citing Bertoin (1996), p. 210.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory AvramDividend.Classical RefractedLevy2010
open scoped NNReal

universe u

theorem RefractedLevy2010.Bridges.commonLawStrongApproximation {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : 0 < δ) (hUBV : ¬ X.BoundedVariation) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (Q : Measure Ω')
      (𝒢 : Filtration ℝ≥0 m') (𝒢n : ℕ → Filtration ℝ≥0 m')
      (Y : SpectrallyNegativeLevy Q 𝒢)
      (Yn : ∀ n,SpectrallyNegativeLevy Q (𝒢n n)),
      𝒢.IsRightContinuous ∧ (∀ n,(𝒢n n).IsRightContinuous) ∧
      (∀ A : Set Ω',Q A=0 → MeasurableSet[𝒢 0] A) ∧
      (∀ n (A : Set Ω'),Q A=0 → MeasurableSet[𝒢n n 0] A) ∧
      ¬ Y.BoundedVariation ∧ X.ψ = Y.ψ ∧
      IdentDistrib (fun ω t => X.X t ω) (fun ω t => Y.X t ω) P Q ∧
      StrongApprox Y Yn δ := by
  sorry
