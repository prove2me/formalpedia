-- Prove2me | Theorems.hex_d1.hex_cd.Thm_RefractedLevy2010_Bridges_truncatedSpectrallyNegativeExponentLimit
-- name    : RefractedLevy2010.Bridges.truncatedSpectrallyNegativeExponentLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:31:26.270399+00:00
-- url     : https://prove2.me/theorems/d1cd2640-4e69-5bbf-a782-9d1c8830ecfa
-- title:
--   The exact spectrally negative exponents converge as the cutoff shrinks
-- statement:
--   The exact spectrally negative exponents converge as the cutoff shrinks.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology NNReal
noncomputable section

theorem RefractedLevy2010.Bridges.truncatedSpectrallyNegativeExponentLimit {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (θ : ℝ) (hθ : 0≤θ) (r : ℕ → ℝ) (hr : ∀ n,0≤r n)
    (hR : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => laplaceExponent X.c X.σ (X.ν.restrict (Iic (-r n))) θ) atTop (𝓝 (X.ψ θ))  := by sorry
