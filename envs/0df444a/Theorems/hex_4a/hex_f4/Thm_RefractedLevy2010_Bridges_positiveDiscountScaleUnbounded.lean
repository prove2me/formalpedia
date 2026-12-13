-- Prove2me | Theorems.hex_4a.hex_f4.Thm_RefractedLevy2010_Bridges_positiveDiscountScaleUnbounded
-- name    : RefractedLevy2010.Bridges.positiveDiscountScaleUnbounded
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T10:41:56.539461+00:00
-- url     : https://prove2.me/theorems/4af47a57-5a86-576f-bdde-7e4a924a9c9f
-- title:
--   Positive-discount scale functions cannot plateau
-- statement:
--   If the scale function were bounded by its level at the threshold, its Laplace transform would stay bounded at the positive inverse root. Its exact transform instead diverges there.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem RefractedLevy2010.Bridges.positiveDiscountScaleUnbounded {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (p q b : ℝ) (hp : 0 < p) (hb : 0 ≤ b) (hroot : X.ψ p = q)
    (htail : ∀ θ > p, q < X.ψ θ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∃ x > b, W b < W x  := by sorry
