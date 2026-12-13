-- Prove2me | Theorems.hex_4f.hex_16.Thm_RefractedLevy2010_Bridges_classicalScaleRatioMonotone
-- name    : RefractedLevy2010.Bridges.classicalScaleRatioMonotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:03:21.574683+00:00
-- url     : https://prove2.me/theorems/4f16e2ce-fe5c-5a55-a921-818ed0f60667
-- title:
--   The classical scale ratio is increasing in the starting level
-- statement:
--   Two reserves driven by the same Lévy path have the same shifted upper clock; raising the reserve delays the lower clock. Compare discounted upper-exit payoffs and use the exact exit ratio.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.classicalScaleRatioMonotone {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous] (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (h : ℝ) (hh : 0 < h) :
    MonotoneOn (fun x => W x / W (x+h)) (Ici (0 : ℝ))  := by sorry
