-- Prove2me | Theorems.hex_81.hex_47.Thm_RefractedLevy2010_Bridges_refractedKernelBandShape
-- name    : RefractedLevy2010.Bridges.refractedKernelBandShape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:06:49.981386+00:00
-- url     : https://prove2.me/theorems/814767b6-544e-5fff-941b-2f905740cf62
-- title:
--   Measurability and compact bounds for refracted band kernels
-- statement:
--   Use local scale derivative integrability, monotonicity and a uniform bound on the finite convolution.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 650000

theorem RefractedLevy2010.Bridges.refractedKernelBandShape {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q δ b x a : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hxa : x ≤ a)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W) (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V) :
    Measurable (kernel W V δ b x) ∧ Measurable (fun y => w W V δ b x y) ∧
    (∀ y ∈ Icc 0 a, 0 ≤ kernel W V δ b x y ∧
      kernel W V δ b x y ≤ W a + (1+δ*W a)*V a) ∧
    (∀ y ∈ Icc 0 b, x ≤ b → w W V δ b x y = W (x-y))  := by sorry
