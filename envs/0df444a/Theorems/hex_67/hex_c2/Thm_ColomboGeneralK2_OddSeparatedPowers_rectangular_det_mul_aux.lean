-- Prove2me | Theorems.hex_67.hex_c2.Thm_ColomboGeneralK2_OddSeparatedPowers_rectangular_det_mul_aux
-- name    : ColomboGeneralK2.OddSeparatedPowers.rectangular_det_mul_aux
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:35.453973+00:00
-- url     : https://prove2.me/theorems/67c22046-b4dd-530d-8d79-0cc69feff63b
-- title:
--   Odd Separated Powers: rectangular det mul aux
-- statement:
--   The cancellation used in the determinant expansion when the chosen
--   intermediate-index map repeats a value.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L347-L365
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L347-L365

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section

theorem ColomboGeneralK2.OddSeparatedPowers.rectangular_det_mul_aux {m n : Nat} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {p : Fin m → Fin n}
    (hp : ¬Function.Injective p) :
    (∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ *
      ∏ i, A (σ i) (p i) * B (p i) i) = 0 := by sorry
