-- Prove2me | Theorems.hex_a1.hex_73.Thm_RefractedLevy2010_Bridges_completedSpectrallyNegativeDriver
-- name    : RefractedLevy2010.Bridges.completedSpectrallyNegativeDriver
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:10:15.220488+00:00
-- url     : https://prove2.me/theorems/a17393ed-afd1-565e-9f59-12f520fbb5e7
-- title:
--   Complete a spectrally negative driver without changing its exponent
-- statement:
--   Complete the underlying law while retaining all filtration sections; the marginal increment laws and Laplace integrals stay unchanged.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.completedSpectrallyNegativeDriver {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (𝓕' : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (Y : SpectrallyNegativeLevy P.completion 𝓕'),
      Y.σ = X.σ ∧ Y.ν = X.ν ∧ Y.ψ = X.ψ ∧ Y.drift = X.drift  := by sorry
