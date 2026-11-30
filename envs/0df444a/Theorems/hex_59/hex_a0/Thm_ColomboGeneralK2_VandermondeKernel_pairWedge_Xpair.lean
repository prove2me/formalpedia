-- Prove2me | Theorems.hex_59.hex_a0.Thm_ColomboGeneralK2_VandermondeKernel_pairWedge_Xpair
-- name    : ColomboGeneralK2.VandermondeKernel.pairWedge_Xpair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:12.986771+00:00
-- url     : https://prove2.me/theorems/59a0b2ce-60d4-54a8-87ce-cbbe841d6221
-- title:
--   Vandermonde Kernel: pair Wedge Xpair
-- statement:
--   The Vandermonde Kernel construction uses the pair Wedge Xpair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L341-L346
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L341-L346

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

theorem ColomboGeneralK2.VandermondeKernel.pairWedge_Xpair (m : Nat) (x : Fin (2 * m) → K)
    (t : Fin (m + 2)) (i j : Fin (2 * m)) :
    ColomboGeneralK2.pairWedge (Xpair m x) t i j =
      x i ^ (t : Nat) * x j ^ (2 * m + 3 - (t : Nat)) -
        x i ^ (2 * m + 3 - (t : Nat)) * x j ^ (t : Nat) := by sorry
