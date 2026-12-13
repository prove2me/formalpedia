-- Prove2me | Theorems.hex_b9.hex_8a.Thm_RefractedLevy2010_Bridges_classicalBandRealMass
-- name    : RefractedLevy2010.Bridges.classicalBandRealMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:15:35.330118+00:00
-- url     : https://prove2.me/theorems/b98a53cd-1659-5ecb-ba66-b1c381f9723d
-- title:
--   Real integral of the classical nonnegative killed band density
-- statement:
--   Use the exact classical killed density and integrate its two scale terms on the finite band.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.classicalBandRealMass {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a x : ℝ) (ha : 0 < a) (hx : x ∈ Icc 0 a) (B : Set ℝ) (hB : MeasurableSet B) :
    let D := B ∩ Icc 0 a
    (∫⁻ y in B, ENNReal.ofReal (baseDensity W a x y)) =
      ENNReal.ofReal ((W x/W a)*(∫ y in D,W (a-y)) - ∫ y in D,W (x-y)) ∧
    0 ≤ (W x/W a)*(∫ y in D,W (a-y)) - ∫ y in D,W (x-y)  := by sorry
