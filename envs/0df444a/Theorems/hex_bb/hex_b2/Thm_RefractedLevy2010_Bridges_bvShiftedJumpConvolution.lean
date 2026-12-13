-- Prove2me | Theorems.hex_bb.hex_b2.Thm_RefractedLevy2010_Bridges_bvShiftedJumpConvolution
-- name    : RefractedLevy2010.Bridges.bvShiftedJumpConvolution
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:57:08.466483+00:00
-- url     : https://prove2.me/theorems/bbb2ad78-a544-5a5f-bffb-99eb7a853027
-- title:
--   Single shifted bounded-variation jump convolution identity
-- statement:
--   Show the single kernel convolution from the classical killed law and the shifted scale Laplace transform. Theorem 16 is obtained by subtracting the two evaluations. Keep bounded variation and arbitrary nonnegative discount.
-- source:
--   Kyprianou and Loeffen (2010), Theorem 16, equations (4.14)–(4.17).

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.bvShiftedJumpConvolution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (m z : ℝ) (hm : 0 ≤ m) (hmz : m ≤ z) :
    let J (s : ℝ) := ∫ y in Iio (-s), W (s+y+m) ∂X.ν
    IntegrableOn (fun s => J s * V (z-m-s)) (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ), J s * V (z-m-s)) =
        (X.drift-δ)*W m*V (z-m) - w W V δ m z 0 := by sorry
