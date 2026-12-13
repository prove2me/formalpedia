-- Prove2me | Theorems.hex_5d.hex_69.Thm_RefractedLevy2010_Bridges_noZeroLandingInBand
-- name    : RefractedLevy2010.Bridges.noZeroLandingInBand
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:52:41.025484+00:00
-- url     : https://prove2.me/theorems/5d69acae-5ba3-5b23-8bcd-6ea7fc054051
-- title:
--   A nonzero jump cannot land exactly at zero during killed occupation
-- statement:
--   The integrated intensity of a jump landing exactly at zero is zero because the individual Lévy atoms form a countable set and occupation has a density.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.noZeroLandingInBand {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : Regular U)
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕 τ)
    (q : ℝ) (d : ℝ → ℝ) (hD : HasDensity P U q τ d)
    (hΔm : ∀ ω, Measurable (fun t : ℝ≥0 => X.X t ω-Function.leftLim (fun s => X.X s ω) t))
    (hJ : ∀ᵐ ω ∂P, ∀ t > 0, U t ω-leftValue U t ω =
      X.X t ω-Function.leftLim (fun s => X.X s ω) t) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : ℝ≥0∞) ≤ τ ω →
      U t ω-leftValue U t ω ≠ 0 → U t ω ≠ 0  := by sorry
