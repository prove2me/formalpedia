-- Prove2me | Theorems.hex_c4.hex_a8.Thm_ssc_d1_binary_factor_match
-- name    : ssc_d1_binary_factor_match
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:45.836311+00:00
-- url     : https://prove2.me/theorems/c4a83a74-1c3d-5a7a-8a78-0a552253cd1b
-- title:
--   Coefficient form of monic factorization
-- statement:
--   The finite coefficient test succeeds precisely when the two proposed monic words multiply to the candidate polynomial.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), computational ingredients of the contraction theorem and its Boolean specialization. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_eb.hex_52.Def_SscModulusSearch

open Ssc.D1

theorem ssc_d1_binary_factor_match {l r n : ℕ} (split : l+r=n) (v : Fin l → Bool) (u : Fin r → Bool) (w : Fin n → Bool) :
    factorMatch v u w=true ↔ wordPolynomial (R:=ZMod 2) w=wordPolynomial v*wordPolynomial u := by sorry
