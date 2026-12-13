-- Prove2me | Theorems.hex_87.hex_e5.Thm_RefractedLevy2010_Bridges_rootShiftedTailAlgebra
-- name    : RefractedLevy2010.Bridges.rootShiftedTailAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:45:15.974385+00:00
-- url     : https://prove2.me/theorems/87e5d3dc-0edc-56fb-afcb-7801b98e98e0
-- title:
--   An exact shifted derivative tail at the positive root
-- statement:
--   Translate the tail, then apply the scaled root Laplace transform and integration by parts.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.rootShiftedTailAlgebra {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (δ q r b y : ℝ) (hδ : 0 < δ) (hq : 0 ≤ q) (hr : 0 < r) (hyb : y ≤ b)
    (hrψ : X.ψ r-q = δ*r) (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    tailLaplace (fun z => deriv W (z-y)) r b =
      Real.exp (-r*y)*tailLaplace (deriv W) r (b-y)  := by sorry
