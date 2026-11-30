-- Prove2me | Theorems.hex_72.hex_8d.Thm_ColomboGeneralK2_OddSlidingRootBasis_det_evalMatrix_pos
-- name    : ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:38:49.081302+00:00
-- url     : https://prove2.me/theorems/728dd54e-bf96-5a59-8150-1fba6e4a1808
-- title:
--   Odd Sliding Root Basis: det eval Matrix pos
-- statement:
--   Strict cross ordering of the roots and strict increase of the evaluation
--   points make the row-polynomial/column-point determinant positive.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L247-L252
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L247-L252

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem ColomboGeneralK2.OddSlidingRootBasis.det_evalMatrix_pos (q : ℕ) (A B : ℕ → F) (y : Fin q → F)
    (hcross : ∀ i j : ℕ, i < j → j < q → A j < B i)
    (hy : StrictMono y) :
    0 < (evalMatrix q A B y).det := by sorry
