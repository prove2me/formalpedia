-- Prove2me | Theorems.hex_da.hex_e0.Thm_ColomboGeneralK2_VandermondeKernel_selectedPairDet_normalizedYpair_eq_rawYpair
-- name    : ColomboGeneralK2.VandermondeKernel.selectedPairDet_normalizedYpair_eq_rawYpair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:31:18.777137+00:00
-- url     : https://prove2.me/theorems/dae0e8de-0714-545f-b3fe-241d1619178c
-- title:
--   Vandermonde Kernel: selected Pair Det normalized Ypair eq raw Ypair
-- statement:
--   Every selected two-pair minor is unchanged by normalizing the `Y` rows.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L379-L385
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/VandermondeKernel.lean#L379-L385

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

theorem ColomboGeneralK2.VandermondeKernel.selectedPairDet_normalizedYpair_eq_rawYpair (m : Nat)
    (x : Fin (2 * m) → K) (pairs : List.Vector (Fin (m + 2)) 2) :
    ColomboGeneralK2.selectedPairDet (normalizedYpair m x) pairs =
      ColomboGeneralK2.selectedPairDet (rawYpair m x) pairs := by sorry
