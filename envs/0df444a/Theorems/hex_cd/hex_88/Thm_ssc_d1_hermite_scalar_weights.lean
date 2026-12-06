-- Prove2me | Theorems.hex_cd.hex_88.Thm_ssc_d1_hermite_scalar_weights
-- name    : ssc_d1_hermite_scalar_weights
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:02.534641+00:00
-- url     : https://prove2.me/theorems/cd88f04d-04bb-538e-ba45-34c4efe6f264
-- title:
--   A shared denominator for the scalar Hermite weights and evaluation arguments
-- statement:
--   The scalar grid weights share a power of the grid factorial as a denominator, and each may be bounded in absolute value by the corresponding grid-length power. Evaluating at the origin uses a normalized shift of absolute value at most one.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, recombination arithmetic. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_0f.hex_bd.Def_SscFractionSize

theorem ssc_d1_hermite_scalar_weights {a : ℕ} (b t : Ssc.D1.Grid a) (u h i : ℕ) :
    let N := 2^(a+1)
    let L := N*(h*u)
    let rep := Ssc.D1.centeredGridRep b
    let w := Ssc.D1.gridWeight rep u h t
    let z := -(rep t:ℚ)/(2:ℚ)^(a+1)
    w.den∣N.factorial^L ∧ |w|≤(N:ℚ)^L ∧ (z^i).den∣N.factorial^i ∧ |z^i|≤1 := by sorry
