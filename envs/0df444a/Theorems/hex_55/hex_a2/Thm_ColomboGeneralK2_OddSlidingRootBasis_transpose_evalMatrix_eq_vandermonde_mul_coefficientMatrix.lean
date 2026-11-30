-- Prove2me | Theorems.hex_55.hex_a2.Thm_ColomboGeneralK2_OddSlidingRootBasis_transpose_evalMatrix_eq_vandermonde_mul_coefficientMatrix
-- name    : ColomboGeneralK2.OddSlidingRootBasis.transpose_evalMatrix_eq_vandermonde_mul_coefficientMatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:38:36.019419+00:00
-- url     : https://prove2.me/theorems/55a21eef-665a-4f36-8880-385ab6790299
-- title:
--   Odd Sliding Root Basis: transpose eval Matrix eq vandermonde mul coefficient Matrix
-- statement:
--   The Odd Sliding Root Basis construction uses the transpose eval Matrix eq vandermonde mul coefficient Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L170-L189
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L170-L189

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section

theorem ColomboGeneralK2.OddSlidingRootBasis.transpose_evalMatrix_eq_vandermonde_mul_coefficientMatrix
    (q : ℕ) (A B : ℕ → R) (y : Fin q → R) :
    (evalMatrix q A B y)ᵀ =
      Matrix.vandermonde y * coefficientMatrix q A B := by sorry
