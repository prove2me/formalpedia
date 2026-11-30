-- Prove2me | Theorems.hex_4b.hex_37.Thm_ColomboGeneralK2_VandermondeKernel_horizontalBlocks_inr
-- name    : ColomboGeneralK2.VandermondeKernel.horizontalBlocks_inr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:30:18.66113+00:00
-- url     : https://prove2.me/theorems/4b37cc43-c96f-5b0f-85aa-107d19640c8b
-- title:
--   Vandermonde Kernel: horizontal Blocks inr
-- statement:
--   The Vandermonde Kernel construction uses the horizontal Blocks inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L435-L438
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L435-L438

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
omit [Field K]

theorem ColomboGeneralK2.VandermondeKernel.horizontalBlocks_inr {rows low high : Type*}
    (L : Matrix rows low K) (H : Matrix rows high K) (i : rows) (j : high) :
    horizontalBlocks L H i (Sum.inr j) = H i j := by sorry

attribute [defeq] ColomboGeneralK2.VandermondeKernel.horizontalBlocks_inr
