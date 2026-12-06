-- Prove2me | Theorems.hex_49.hex_12.Thm_ssc_d1_hermite_precision
-- name    : ssc_d1_hermite_precision
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:25.471299+00:00
-- url     : https://prove2.me/theorems/491298b7-d7e9-585f-98e3-699d6bc16fc1
-- title:
--   Finite-precision Hermite recombination preserves the requested output bits
-- statement:
--   In each rational coordinate, recovering at zero from quotient coefficients at their prescribed precisions incurs at most the stated valuation losses of the weight and the evaluation argument. The ultrametric inequality keeps the final error within the requested precision even after summing over all coefficients and nodes. This uses the taper bounds and the actual precisions of Lemma D.5.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, propagation of the finite-precision errors. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_c4.hex_60.Def_SscHermite
import Mathlib.NumberTheory.Padics.PadicNorm

theorem ssc_d1_hermite_precision {ι : Type} (nodes : Finset ι) (order D : ι → ℕ) (p h M a : ℕ)
    (weight argument : ι → ℚ) (exact approx : ι → ℕ → ℚ)
    (taper : ∀ t ∈ nodes, order t ≤ 4*M)
    (weightBound : ∀ t ∈ nodes, padicNorm 2 (weight t) ≤ (2:ℚ)^(6*h*D t))
    (argumentBound : ∀ t ∈ nodes, padicNorm 2 (argument t) ≤ (2:ℚ)^(a+1))
    (jetPrecision : ∀ t ∈ nodes, ∀ j < order t, padicNorm 2 (approx t j - exact t j) ≤
      1/(2:ℚ)^(p + 8*h*D t + 8*M*(a+1))) :
    padicNorm 2 (Ssc.D1.combineJets nodes order weight argument approx -
      Ssc.D1.combineJets nodes order weight argument exact) ≤ 1/(2:ℚ)^p := by sorry
