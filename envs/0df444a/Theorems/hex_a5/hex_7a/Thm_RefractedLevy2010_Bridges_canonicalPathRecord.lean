-- Prove2me | Theorems.hex_a5.hex_7a.Thm_RefractedLevy2010_Bridges_canonicalPathRecord
-- name    : RefractedLevy2010.Bridges.canonicalPathRecord
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:30:34.041661+00:00
-- url     : https://prove2.me/theorems/a57a959b-f5d3-5e64-a749-9ec666d55fcc
-- title:
--   Small-universe canonical path law with the same Lévy exponent
-- statement:
--   Push the measure to the range of entire sample paths and use the canonical past filtration. All path properties, stationary and independent increments, and Laplace integrals transfer while the triplet stays the same.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open AvramDividend.Classical MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.canonicalPathRecord {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) :
    ∃ (S : Type) (mS : MeasurableSpace S) (Q : @Measure S mS)
      (𝓖 : Filtration ℝ≥0 mS) (Y : SpectrallyNegativeLevy Q 𝓖),
      Y.ψ = X.ψ  := by sorry
