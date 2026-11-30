-- Prove2me | Theorems.hex_72.hex_b1.Thm_ColomboGeneralK2_OddSlidingRootBasis_crossGapProduct_pos
-- name    : ColomboGeneralK2.OddSlidingRootBasis.crossGapProduct_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:38:32.40745+00:00
-- url     : https://prove2.me/theorems/72b1958e-4100-5771-af53-61105eab47c0
-- title:
--   Odd Sliding Root Basis: cross Gap Product pos
-- statement:
--   The paper's strict cross ordering `A_j < B_i` for `i < j` makes every
--   factor in the coefficient determinant positive.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L222-L232
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSlidingRootBasis.lean#L222-L232

import Mathlib.LinearAlgebra.Vandermonde
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSlidingRootBasis
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable section
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

theorem ColomboGeneralK2.OddSlidingRootBasis.crossGapProduct_pos (q : ℕ) (A B : ℕ → F)
    (hcross : ∀ i j : ℕ, i < j → j < q → A j < B i) :
    0 < crossGapProduct q A B := by sorry
