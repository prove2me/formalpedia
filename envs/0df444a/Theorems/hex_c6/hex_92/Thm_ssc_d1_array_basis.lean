-- Prove2me | Theorems.hex_c6.hex_92.Thm_ssc_d1_array_basis
-- name    : ssc_d1_array_basis
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:51.900434+00:00
-- url     : https://prove2.me/theorems/c692e0c0-9305-5c45-9568-e359de53e715
-- title:
--   Uniqueness of dense power-basis coordinates
-- statement:
--   Evaluating a vector of the monic quotient degree in the power basis is a bijection. Every entry is exactly the corresponding coefficient of the canonical remainder.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, finite-ring representation. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_7c.hex_21.Def_SscRingCode

theorem ssc_d1_array_basis {R : Type} [CommRing R] (f : Polynomial R) (mon : f.Monic) (n : ℕ) (degree : f.natDegree=n) :
    let read := Ssc.D1.RingCode.evaluate (n:=n) (AdjoinRoot.of f) (AdjoinRoot.root f)
    Function.Bijective read ∧ ∀ (x : Vector R n) (i : Fin n),
      ((AdjoinRoot.modByMonicHom mon) (read x)).coeff i.val=x.get i := by sorry
