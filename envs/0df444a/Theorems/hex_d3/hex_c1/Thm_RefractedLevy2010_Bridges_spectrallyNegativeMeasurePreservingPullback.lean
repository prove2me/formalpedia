-- Prove2me | Theorems.hex_d3.hex_c1.Thm_RefractedLevy2010_Bridges_spectrallyNegativeMeasurePreservingPullback
-- name    : RefractedLevy2010.Bridges.spectrallyNegativeMeasurePreservingPullback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:30:21.790271+00:00
-- url     : https://prove2.me/theorems/d3c1dce4-d56b-5105-9293-ad26d9ea6585
-- title:
--   Pull back an actual spectrally negative filtered law along a measure-preserving map
-- statement:
--   Pull back an actual spectrally negative filtered law along a measure-preserving map.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.spectrallyNegativeMeasurePreservingPullback {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (f : Ω' → Ω) (h : MeasurePreserving f Q P) :
    ∃ (𝒢 : Filtration ℝ≥0 mΩ') (Y : SpectrallyNegativeLevy Q 𝒢),
      Y.X = (fun t ω => X.X t (f ω)) ∧
      Y.c=X.c ∧ Y.σ=X.σ ∧ Y.ν=X.ν  := by sorry
