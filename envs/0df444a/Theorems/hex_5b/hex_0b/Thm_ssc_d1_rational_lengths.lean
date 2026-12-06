-- Prove2me | Theorems.hex_5b.hex_0b.Thm_ssc_d1_rational_lengths
-- name    : ssc_d1_rational_lengths
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:46.081483+00:00
-- url     : https://prove2.me/theorems/5b0bda66-0688-5467-822f-ca9bcafb94eb
-- title:
--   Polynomial lengths of the Hermite work arrays
-- statement:
--   The local weight, its geometric inverse, and the quotient jet each have polynomially many rational coefficients in the grid size and local multiplicity.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, storage for Hermite coefficients. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery

theorem ssc_d1_rational_lengths {a p : ℕ} (rep : Ssc.D1.Grid a → ℤ) (u h : ℕ) (t : Ssc.D1.Grid a) (data : ℕ → ZMod (2^p)) :
    let K := h*u
    let B := 1+2^(a+1)*(1+2*K)
    let order := h*(u-Ssc.D1.gridLevel t)
    (Ssc.D1.RationalJet.localWeight rep u h t).length ≤ B ∧
    (Ssc.D1.RationalJet.inverse (Ssc.D1.RationalJet.localWeight rep u h t) order).length ≤ 1+order*(1+B) ∧
    (Ssc.D1.RationalJet.quotientJet rep u h t data).length ≤ order+(1+order*(1+B)) := by sorry
