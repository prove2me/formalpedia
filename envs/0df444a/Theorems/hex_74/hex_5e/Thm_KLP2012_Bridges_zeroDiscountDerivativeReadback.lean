-- Prove2me | Theorems.hex_74.hex_5e.Thm_KLP2012_Bridges_zeroDiscountDerivativeReadback
-- name    : KLP2012.Bridges.zeroDiscountDerivativeReadback
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:45:22.743523+00:00
-- url     : https://prove2.me/theorems/745e821d-ebd0-52ce-9b71-d188892b3f74
-- title:
--   The positive-unit-discount and zero-discount scale derivatives differ at the origin by the product of the scale values
-- statement:
--   The positive-unit-discount and zero-discount scale derivatives differ at the origin by the product of the scale values.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.zeroDiscountDerivativeReadback {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W) (hV : IsScaleFunction X 1 V) :
    Tendsto (fun x=>deriv V x-deriv W x) (𝓝[>] (0:ℝ)) (𝓝 (V 0*W 0))  := by sorry
