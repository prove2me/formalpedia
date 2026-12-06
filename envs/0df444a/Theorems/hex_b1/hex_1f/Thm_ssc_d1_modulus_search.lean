-- Prove2me | Theorems.hex_b1.hex_1f.Thm_ssc_d1_modulus_search
-- name    : ssc_d1_modulus_search
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:40.532239+00:00
-- url     : https://prove2.me/theorems/b11f07fa-aa83-5ecb-826e-99c074ed1b42
-- title:
--   Deterministic construction of the D.1 extension modulus
-- statement:
--   The degree-e word search always returns a monic integral polynomial with binary coefficients and irreducible binary reduction. The complete factor-testing search space, across all candidate polynomials, consists of (e−1)4^e factor pairs.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, choosing the binary extension. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_eb.hex_52.Def_SscModulusSearch

theorem ssc_d1_modulus_search (e : ℕ) (positive : 0<e) :
    (∃ w : Fin e → Bool, Ssc.D1.selectModulus e=some w ∧
      let f := Ssc.D1.wordPolynomial (R:=ℤ) w
      f.Monic ∧ f.natDegree=e ∧ (∀ j, f.coeff j=0 ∨ f.coeff j=1) ∧ Irreducible (f.map (Int.castRingHom (ZMod 2)))) ∧
    (Ssc.D1.RingCode.bitWords e).length*((Finset.range (e-1)).sum (fun k =>
      (Ssc.D1.RingCode.bitWords (k+1)).length*(Ssc.D1.RingCode.bitWords (e-(k+1))).length))=(e-1)*(2^e)^2 := by sorry
