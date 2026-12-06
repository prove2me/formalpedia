-- Prove2me | Theorems.hex_7a.hex_87.Thm_ssc_d1_selected_block_output
-- name    : ssc_d1_selected_block_output
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:21.947008+00:00
-- url     : https://prove2.me/theorems/7a87622a-3310-52bc-bcbc-6340b4659bbb
-- title:
--   Original contraction output with selected modulus, computed tables and dense interpolation
-- statement:
--   For every admissible original input, the deterministic search finds the extension modulus, and the full array recursion with its selected binary coefficients returns exactly the original contraction bit string.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, recursive algorithm correctness. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_a1.hex_40.Def_SscBlockOutput

theorem ssc_d1_selected_block_output (C b : ℕ) (hC : 0<C) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (admissible : Ssc.D1.Admissible C b I) :
    ∃ (d k : ℕ) (w : Fin (d+1) → Bool) (mon : (Ssc.D1.wordPolynomial (R:=ℤ) w).Monic)
      (len : I.ell=k+1), d+1=Ssc.D1.extensionDegree C I.s ∧ Ssc.D1.selectModulus (d+1)=some w ∧
      Ssc.D1.blockOutput I entry mon d k len (fun v => Ssc.D1.RingCode.bitVector (p:=v) w)=
        Ssc.D1.record I (Ssc.D1.value I entry) := by sorry
