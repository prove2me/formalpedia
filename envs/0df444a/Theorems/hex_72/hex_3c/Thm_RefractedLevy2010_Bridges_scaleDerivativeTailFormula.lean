-- Prove2me | Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
-- name    : RefractedLevy2010.Bridges.scaleDerivativeTailFormula
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:46:48.713705+00:00
-- url     : https://prove2.me/theorems/723c12f1-38c0-5c16-9a59-cb2b9452059a
-- title:
--   Laplace tail formula for the scale derivative
-- statement:
--   Apply the exact derivative primitive with the moving origin and integrate it against the exponential kernel.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.scaleDerivativeTailFormula {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (b r : ℝ) (hb : 0 ≤ b) (hr : 0 < r)
    (hI : IntegrableOn (fun s => Real.exp (-r*s)*W s) (Ioi b)) :
    IntegrableOn (fun s => Real.exp (-r*s)*deriv W s) (Ioi b) ∧
      tailLaplace (deriv W) r b = r*tailLaplace W r b-Real.exp (-r*b)*W b  := by sorry
