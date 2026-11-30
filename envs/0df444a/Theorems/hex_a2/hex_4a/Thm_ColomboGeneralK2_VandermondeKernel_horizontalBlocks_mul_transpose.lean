-- Prove2me | Theorems.hex_a2.hex_4a.Thm_ColomboGeneralK2_VandermondeKernel_horizontalBlocks_mul_transpose
-- name    : ColomboGeneralK2.VandermondeKernel.horizontalBlocks_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:33:14.405131+00:00
-- url     : https://prove2.me/theorems/a24a23ea-d0a6-50b4-8b08-d1557a61f69e
-- title:
--   Vandermonde Kernel: horizontal Blocks mul transpose
-- statement:
--   The Vandermonde Kernel construction uses the horizontal Blocks mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L446-L454
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L446-L454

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

theorem ColomboGeneralK2.VandermondeKernel.horizontalBlocks_mul_transpose {rows rows' low high : Type*}
    [Fintype low] [Fintype high]
    (A : Matrix rows low K) (B : Matrix rows high K)
    (C : Matrix rows' low K) (D : Matrix rows' high K) :
    horizontalBlocks A B * (horizontalBlocks C D)ᵀ =
      A * Cᵀ + B * Dᵀ := by sorry
