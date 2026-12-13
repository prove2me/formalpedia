-- Prove2me | Theorems.hex_d2.hex_63.Thm_KLP2012_Bridges_driverWithMappedFiltration
-- name    : KLP2012.Bridges.driverWithMappedFiltration
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:19:14.821521+00:00
-- url     : https://prove2.me/theorems/d2635bac-63b3-5105-bf8f-e8dec3a6ffea
-- title:
--   Measure-preserving pullback preserves the specified comap filtration of a spectrally negative Lévy driver
-- statement:
--   Measure-preserving pullback preserves the specified comap filtration of a spectrally negative Lévy driver.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem KLP2012.Bridges.driverWithMappedFiltration {Ω Ω' : Type*} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (f : Ω' → Ω) (h : MeasurePreserving f Q P) :
    ∃ (𝒢 : Filtration ℝ≥0 mΩ') (Y : SpectrallyNegativeLevy Q 𝒢),
      (∀ t, 𝒢 t = MeasurableSpace.comap f (𝓕 t)) ∧
      Y.X = (fun t ω => X.X t (f ω)) ∧
      Y.c=X.c ∧ Y.σ=X.σ ∧ Y.ν=X.ν  := by sorry
