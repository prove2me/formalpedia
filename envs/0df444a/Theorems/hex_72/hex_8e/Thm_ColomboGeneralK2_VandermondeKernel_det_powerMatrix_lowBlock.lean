-- Prove2me | Theorems.hex_72.hex_8e.Thm_ColomboGeneralK2_VandermondeKernel_det_powerMatrix_lowBlock
-- name    : ColomboGeneralK2.VandermondeKernel.det_powerMatrix_lowBlock
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:39.873261+00:00
-- url     : https://prove2.me/theorems/728e9538-ff08-5193-a4d5-dff9d18a5600
-- title:
--   Vandermonde Kernel: det power Matrix low Block
-- statement:
--   Consequently, the leading square minor has the standard Vandermonde product.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L68-L71
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L68-L71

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

theorem ColomboGeneralK2.VandermondeKernel.det_powerMatrix_lowBlock (m : Nat) (x : Fin (2 * m) → K) :
    ((powerMatrix m x).submatrix id (lowColumn m)).det =
      ∏ i : Fin (2 * m), ∏ j ∈ Finset.Ioi i, (x j - x i) := by sorry
