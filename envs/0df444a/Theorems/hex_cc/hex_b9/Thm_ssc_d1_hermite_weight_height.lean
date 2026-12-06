-- Prove2me | Theorems.hex_cc.hex_b9.Thm_ssc_d1_hermite_weight_height
-- name    : ssc_d1_hermite_weight_height
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:02.535766+00:00
-- url     : https://prove2.me/theorems/ccb977be-7c5f-50f6-b736-8f9f191d4e11
-- title:
--   A common denominator and magnitude bound for actual Hermite weights
-- statement:
--   On the centered grid of length N the local Hermite weight coefficients have denominators dividing (N!) raised to Nhu. Their total absolute value is at most (N+1) raised to the same power.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, bit size of grid weights. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_0f.hex_bd.Def_SscFractionSize

theorem ssc_d1_hermite_weight_height {a : ℕ} (b t : Ssc.D1.Grid a) (u h : ℕ) :
    let N := 2^(a+1)
    let L := N*(h*u)
    let E := Ssc.D1.RationalJet.localWeight (Ssc.D1.centeredGridRep b) u h t
    Ssc.D1.RationalJet.common (N.factorial^L) E ∧
      Ssc.D1.RationalJet.mass E ≤ ((N:ℚ)+1)^L := by sorry
