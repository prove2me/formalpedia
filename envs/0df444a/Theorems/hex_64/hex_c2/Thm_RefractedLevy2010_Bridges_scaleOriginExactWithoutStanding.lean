-- Prove2me | Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
-- name    : RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:25:59.960659+00:00
-- url     : https://prove2.me/theorems/64c2061a-66e5-584a-a73d-00826dd44056
-- title:
--   Exact origin value for both bounded and unbounded variation scales
-- statement:
--   The bounded-variation drift determines the origin value. In unbounded variation, add deterministic drift and use the validated shifted origin limit.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Classical
noncomputable section

theorem RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    W 0 = if X.BoundedVariation then X.drift⁻¹ else 0  := by sorry
