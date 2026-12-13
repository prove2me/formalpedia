-- Prove2me | Theorems.hex_be.hex_d2.Thm_RefractedLevy2010_Bridges_classicalJumpConvolution
-- name    : RefractedLevy2010.Bridges.classicalJumpConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T12:07:37.555209+00:00
-- url     : https://prove2.me/theorems/bed2319f-1bcf-562e-9a5c-01689b2f2ccf
-- title:
--   The classical bounded-variation jump convolution at the inner boundary
-- statement:
--   For the classical process started at the inner boundary m, the negative-jump mark expectation before exiting the band gives the convolution of the shifted jump kernel with the classical scale. The identity is the classical drift term minus the scale at the translated endpoint.
-- source:
--   Kyprianou and Loeffen (2010), equation (4.14).

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.classicalJumpConvolution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hBV : X.BoundedVariation) (hd : 0 < X.drift)
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    (∫ s in Ioc (0 : ℝ) t, (∫ y in Iio (-s), W (s+y+m) ∂X.ν)*W (t-s)) =
      X.drift*W m*W t - W (m+t) := by sorry
