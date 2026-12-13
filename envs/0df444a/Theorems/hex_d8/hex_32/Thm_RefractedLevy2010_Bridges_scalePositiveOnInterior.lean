-- Prove2me | Theorems.hex_d8.hex_32.Thm_RefractedLevy2010_Bridges_scalePositiveOnInterior
-- name    : RefractedLevy2010.Bridges.scalePositiveOnInterior
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:47:10.724067+00:00
-- url     : https://prove2.me/theorems/d8322f82-f75a-57a1-b34a-18dbe1755b2a
-- title:
--   The actual scale is positive at every positive level
-- statement:
--   The source Chapter 8 model supplies a positive scale. Laplace uniqueness identifies it with the given scale on the positive half-line.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.scalePositiveOnInterior {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    ∀ x : ℝ, 0 < x → 0 < W x  := by sorry
