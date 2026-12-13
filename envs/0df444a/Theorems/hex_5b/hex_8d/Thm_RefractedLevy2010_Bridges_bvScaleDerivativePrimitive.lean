-- Prove2me | Theorems.hex_5b.hex_8d.Thm_RefractedLevy2010_Bridges_bvScaleDerivativePrimitive
-- name    : RefractedLevy2010.Bridges.bvScaleDerivativePrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:03:36.155987+00:00
-- url     : https://prove2.me/theorems/5b8d6913-a74b-529a-91a1-0b27a9f3bda2
-- title:
--   The translated bounded-variation scale derivative has the exact primitive
-- statement:
--   Pass to the right-continuous filtration without changing the Lévy exponent; compare exit ratios and use the boundary-continuous monotone primitive result.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.bvScaleDerivativePrimitive {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    IntegrableOn (fun s => deriv W (m+s)) (Ioc 0 t) ∧
      (∫ s in Ioc (0 : ℝ) t, deriv W (m+s)) = W (m+t) - W m  := by sorry
