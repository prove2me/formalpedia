-- Prove2me | Theorems.hex_9d.hex_dc.Thm_ColomboGeneralK2_VandermondeKernel_powerMatrix_lowBlock
-- name    : ColomboGeneralK2.VandermondeKernel.powerMatrix_lowBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:31.69418+00:00
-- url     : https://prove2.me/theorems/9ddc623d-014d-5302-ad1d-eb7512f36af1
-- title:
--   Vandermonde Kernel: power Matrix low Block
-- statement:
--   The first `2m` columns are literally mathlib's Vandermonde matrix.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L62-L65
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L62-L65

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

theorem ColomboGeneralK2.VandermondeKernel.powerMatrix_lowBlock (m : Nat) (x : Fin (2 * m) → K) :
    (powerMatrix m x).submatrix id (lowColumn m) = Matrix.vandermonde x := by sorry
