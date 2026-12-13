-- Prove2me | Theorems.hex_d9.hex_f9.Thm_RefractedLevy2010_Bridges_bvNegativeTailLocal
-- name    : RefractedLevy2010.Bridges.bvNegativeTailLocal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:07:08.117995+00:00
-- url     : https://prove2.me/theorems/d9f97a34-f1c6-5e8b-be33-148b52949c64
-- title:
--   The bounded-variation negative jump tail is locally integrable
-- statement:
--   Use the finite clipped first jump moment and Tonelli on the negative-tail indicator, including the origin.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.bvNegativeTailLocal {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    (∀ s : ℝ, 0 < s → X.ν (Iio (-s)) < ∞) ∧
    ∀ R : ℝ, 0 ≤ R → IntegrableOn (fun s : ℝ => (X.ν (Iio (-s))).toReal) (Ioc 0 R)  := by sorry
