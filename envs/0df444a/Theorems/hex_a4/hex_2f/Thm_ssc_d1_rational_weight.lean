-- Prove2me | Theorems.hex_a4.hex_2f.Thm_ssc_d1_rational_weight
-- name    : ssc_d1_rational_weight
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:43.572356+00:00
-- url     : https://prove2.me/theorems/a42f2a37-9615-5f03-b5a4-eef71a9451a7
-- title:
--   Finite computation of every local Hermite weight
-- statement:
--   The coefficient list obtained by multiplying powers of normalized linear factors over the grid reads as the exact local weight at the chosen node.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, local Hermite interpolation weights. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery

theorem ssc_d1_rational_weight {a : ℕ} (rep : Ssc.D1.Grid a → ℤ) (u h : ℕ) (t : Ssc.D1.Grid a) :
    Ssc.D1.RingCode.readPolynomial id (Ssc.D1.RationalJet.localWeight rep u h t)=Ssc.D1.localGridWeight rep u h t := by sorry
