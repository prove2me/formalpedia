-- Prove2me | Theorems.hex_6c.hex_2f.Thm_ColomboGeneralK2_VandermondeKernel_rawHighBlock_not_always_one
-- name    : ColomboGeneralK2.VandermondeKernel.rawHighBlock_not_always_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:20:28.700397+00:00
-- url     : https://prove2.me/theorems/6c2f5355-cbe4-4ba8-a4bc-c401c772102f
-- title:
--   Vandermonde Kernel: raw High Block not always one
-- statement:
--   A concrete witness that the unnormalized high block need not be `I₄`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L563-L566
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L563-L566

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

theorem ColomboGeneralK2.VandermondeKernel.rawHighBlock_not_always_one :
    rawHighBlock (K := ℚ) 1 (fun i : Fin 2 ↦ if i = 0 then 0 else 1) 1 0 = -1 := by sorry
