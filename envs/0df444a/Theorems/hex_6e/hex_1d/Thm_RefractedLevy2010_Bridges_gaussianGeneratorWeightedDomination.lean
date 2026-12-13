-- Prove2me | Theorems.hex_6e.hex_1d.Thm_RefractedLevy2010_Bridges_gaussianGeneratorWeightedDomination
-- name    : RefractedLevy2010.Bridges.gaussianGeneratorWeightedDomination
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:05:52.441021+00:00
-- url     : https://prove2.me/theorems/6e1dbef8-d8f5-519e-8eb1-f984db94efe4
-- title:
--   Gaussian harmonicity bounds the second derivative by two controlled jump pieces
-- statement:
--   Gaussian harmonicity bounds the second derivative by two controlled jump pieces.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.gaussianGeneratorWeightedDomination {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (W : ℝ → ℝ) (hW : Monotone W) (hn : ∀ x,0≤W x)
    (q r ε x : ℝ) (hq : 0≤q) (hε : 0<ε) (hε₁ : ε≤1)
    (hFin : X.ν (Iic (-ε))<⊤)
    (hGen : X.generator W x-q*W x=0) :
    let α := X.σ^2/2
    let E := Real.exp (-r*x)
    let L := (X.ν (Iic (-ε))).toReal
    ENNReal.ofReal α*ENNReal.ofReal (E*|iteratedDeriv 2 W x|) ≤
      ENNReal.ofReal (E*((q+L)*W x+(|X.c|+L)*|deriv W x|)) +
        (∫⁻ y in Ioo (-ε) 0, ENNReal.ofReal (E*|W (x+y)-W x-deriv W x*y|) ∂X.ν)  := by sorry
