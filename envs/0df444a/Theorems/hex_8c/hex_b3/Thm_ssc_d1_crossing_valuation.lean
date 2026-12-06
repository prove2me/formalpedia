-- Prove2me | Theorems.hex_8c.hex_b3.Thm_ssc_d1_crossing_valuation
-- name    : ssc_d1_crossing_valuation
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:31.155243+00:00
-- url     : https://prove2.me/theorems/8cb380fd-d518-5c7f-9a0f-853af18351c7
-- title:
--   Valuation of the denominator of a crossing tile
-- statement:
--   Equality of the row bit and the tile bit at the valuation of a nonzero grid shift bounds the valuation of the tile denominator. It is nonzero and has an odd quotient.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, grouping by the bit of the active node. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_30.hex_2c.Def_SscCrossing

theorem ssc_d1_crossing_valuation (t : ℤ) (active : t≠0) (x y₀ : ℕ)
    (equalBit : x.testBit (padicValInt 2 t) = y₀.testBit (padicValInt 2 t)) :
    let h := t-(y₀:ℤ)+x
    h≠0 ∧ ∃ d : ℤ, Odd d ∧ h=2^(padicValInt 2 h)*d ∧ padicValInt 2 h ≤ padicValInt 2 t := by sorry
