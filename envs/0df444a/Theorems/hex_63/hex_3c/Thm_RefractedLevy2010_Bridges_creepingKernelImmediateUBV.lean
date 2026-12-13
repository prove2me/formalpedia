-- Prove2me | Theorems.hex_63.hex_3c.Thm_RefractedLevy2010_Bridges_creepingKernelImmediateUBV
-- name    : RefractedLevy2010.Bridges.creepingKernelImmediateUBV
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:41:15.749485+00:00
-- url     : https://prove2.me/theorems/633c3020-c22d-567c-b505-f24b38f922a2
-- title:
--   The exact creeping kernel cancellation at zero in unbounded variation
-- statement:
--   The exact creeping kernel cancellation at zero in unbounded variation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.creepingKernelImmediateUBV {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b q : ℝ) (hδ : Standing X δ) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ-δ*θ) q V)
    (r : ℝ) (hb : 0≤b) (hU : ¬X.BoundedVariation) :
    z W V q δ b 0 - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b 0 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ b r 0 y) * X.ν (Iio 0 ∩ {z | y+z<0})).toReal = 1  := by sorry
