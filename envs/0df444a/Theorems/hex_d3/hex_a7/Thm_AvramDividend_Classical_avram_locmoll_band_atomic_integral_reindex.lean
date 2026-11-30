-- Prove2me | Theorems.hex_d3.hex_a7.Thm_AvramDividend_Classical_avram_locmoll_band_atomic_integral_reindex
-- name    : AvramDividend.Classical.avram_locmoll_band_atomic_integral_reindex
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:05:39.421225+00:00
-- url     : https://prove2.me/theorems/d3a7b7c6-2233-5745-83b3-ef7043771570
-- title:
--   Countable eligible atomic restriction integral equals the physical-time zero-extended sum
-- statement:
--   Countable eligible atomic restriction integral equals the physical-time zero-extended sum
-- source:
--   Exact atomic integral decomposition of 9391a15d-7ae4-4db1-93a0-da5d719d2d4b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_atomic_integral_reindex
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (H : ℝ≥0)
    (F : ℝ → ℝ) :
    let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ)
    let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
    let μ := (dividendMeasure D ω).restrict S
    Integrable F μ →
    (∫ t in Uᶜ, F t ∂μ) = ∑' s : ℝ≥0, (S ∩ Uᶜ).indicator (fun t : ℝ => μ.real {t} • F t) (s : ℝ) := by sorry
