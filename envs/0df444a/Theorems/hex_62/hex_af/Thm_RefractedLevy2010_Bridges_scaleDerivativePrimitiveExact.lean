-- Prove2me | Theorems.hex_62.hex_af.Thm_RefractedLevy2010_Bridges_scaleDerivativePrimitiveExact
-- name    : RefractedLevy2010.Bridges.scaleDerivativePrimitiveExact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:25:56.92913+00:00
-- url     : https://prove2.me/theorems/62af60dc-bd3a-52cd-b745-b7270326cfe1
-- title:
--   Scale derivatives integrate to the actual translated scale increments
-- statement:
--   The positive-level Lipschitz bound and monotone continuous extension to zero give the exact derivative primitive for both variation regimes.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.scaleDerivativePrimitiveExact {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    IntegrableOn (fun s => deriv W (m+s)) (Ioc 0 t) ∧
      (∫ s in Ioc (0 : ℝ) t, deriv W (m+s)) = W (m+t) - W m  := by sorry
