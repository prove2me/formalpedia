-- Prove2me | Theorems.hex_7b.hex_dc.Thm_RefractedLevy2010_Bridges_shiftedClassicalBandRealMass
-- name    : RefractedLevy2010.Bridges.shiftedClassicalBandRealMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:05:59.86967+00:00
-- url     : https://prove2.me/theorems/7bdcaf06-824d-534a-8993-dc7f1cbe97da
-- title:
--   Real mass of a translated classical band kernel
-- statement:
--   Translate the classical nonnegative real mass identity, ignoring the single lower endpoint in Lebesgue measure.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.shiftedClassicalBandRealMass {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (V : ℝ → ℝ) (hV : IsScaleFunction X q V)
    (a b x : ℝ) (hba : b < a) (hbx : b ≤ x) (hxa : x ≤ a)
    (B : Set ℝ) (hB : MeasurableSet B) :
    let E := B ∩ Ioc b a
    let β := V (x-b)/V (a-b)
    (∫⁻ y in B, ENNReal.ofReal (baseDensity V (a-b) (x-b) (y-b))) =
      ENNReal.ofReal (β*(∫ y in E,V (a-y)) - ∫ y in E,V (x-y)) ∧
    0 ≤ β*(∫ y in E,V (a-y)) - ∫ y in E,V (x-y)  := by sorry
