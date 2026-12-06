-- Prove2me | Theorems.hex_b9.hex_90.Thm_ssc_d1_extension_polynomial
-- name    : ssc_d1_extension_polynomial
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:27.964101+00:00
-- url     : https://prove2.me/theorems/b990a539-17af-5e1e-9280-14102692574a
-- title:
--   Existence of the required monic binary extension polynomial
-- statement:
--   For every positive extension degree e there is a monic integer polynomial of degree e with all coefficients zero or one and irreducible reduction modulo two.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.1, coefficient ring. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_71.hex_ca.Def_SscExtension

theorem ssc_d1_extension_polynomial (e : ℕ) (he : 0 < e) :
    ∃ f : Polynomial ℤ, f.Monic ∧ f.natDegree=e ∧
      (∀ j, f.coeff j=0 ∨ f.coeff j=1) ∧ Irreducible (f.map (Int.castRingHom (ZMod 2))) := by sorry
