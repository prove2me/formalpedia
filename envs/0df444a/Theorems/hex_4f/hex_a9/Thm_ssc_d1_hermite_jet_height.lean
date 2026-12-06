-- Prove2me | Theorems.hex_4f.hex_a9.Thm_ssc_d1_hermite_jet_height
-- name    : ssc_d1_hermite_jet_height
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:01.9284+00:00
-- url     : https://prove2.me/theorems/4fa97347-7761-5e99-9c14-f346bc8f5950
-- title:
--   Common denominators through inverse and quotient jets
-- statement:
--   Every coefficient of the inverse and quotient jets has a denominator dividing a fixed power of the grid factorial. The total absolute size of each coefficient array is bounded as a function of the grid, multiplicity and input precision.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, bit size of local Taylor coefficients. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_0f.hex_bd.Def_SscFractionSize

theorem ssc_d1_hermite_jet_height {a p : ℕ} (b t : Ssc.D1.Grid a) (u h : ℕ) (data : ℕ → ZMod (2^p)) :
    let N := 2^(a+1)
    let L := N*(h*u)
    let m := h*(u-Ssc.D1.gridLevel t)
    let D := N.factorial^L
    let H := ((N:ℚ)+1)^L
    let E := Ssc.D1.RationalJet.localWeight (Ssc.D1.centeredGridRep b) u h t
    let Q := Ssc.D1.RationalJet.quotientJet (Ssc.D1.centeredGridRep b) u h t data
    Ssc.D1.RationalJet.common (D^m) (Ssc.D1.RationalJet.inverse E m) ∧
      Ssc.D1.RationalJet.mass (Ssc.D1.RationalJet.inverse E m) ≤ (2+H)^m ∧
      Ssc.D1.RationalJet.common (D^m) Q ∧
      Ssc.D1.RationalJet.mass Q ≤ (m:ℚ)*(2:ℚ)^p*(2+H)^m := by sorry
