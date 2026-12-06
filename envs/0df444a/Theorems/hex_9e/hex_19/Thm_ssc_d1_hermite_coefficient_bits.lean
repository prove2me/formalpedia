-- Prove2me | Theorems.hex_9e.hex_19.Thm_ssc_d1_hermite_coefficient_bits
-- name    : ssc_d1_hermite_coefficient_bits
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:02.664472+00:00
-- url     : https://prove2.me/theorems/9e1957ed-1be0-5e5f-8b43-18cc6ff591ff
-- title:
--   Polynomial bit length of normalized local Hermite coefficients
-- statement:
--   For every coefficient in a quotient jet the normalized numerator and denominator lie below explicit powers of two. Their exponents are polynomial in the grid length, multiplicity and requested precision.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, rational coefficient encoding. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_0f.hex_bd.Def_SscFractionSize

theorem ssc_d1_hermite_coefficient_bits {a p : ℕ} (b t : Ssc.D1.Grid a) (u h : ℕ) (data : ℕ → ZMod (2^p)) :
    let N := 2^(a+1)
    let L := N*(h*u)
    let m := h*(u-Ssc.D1.gridLevel t)
    let d := (a+1)*N*L*m
    let B := d+m+p+(2+(a+2)*L)*m
    ∀ q ∈ Ssc.D1.RationalJet.quotientJet (Ssc.D1.centeredGridRep b) u h t data,
      q.den ≤ 2^d ∧ q.num.natAbs ≤ 2^B := by sorry
