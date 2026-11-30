-- Prove2me | Theorems.hex_bc.hex_41.Thm_ColomboGeneralK2_OddSeparatedPowers_generalizedVandermonde_det_ne_zero
-- name    : ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_det_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:18:36.889558+00:00
-- url     : https://prove2.me/theorems/bc4122e9-649d-4715-949b-02da97aca76f
-- title:
--   Odd Separated Powers: generalized Vandermonde det ne zero
-- statement:
--   Distinct positive nodes and distinct exponents give a nonsingular
--   generalized Vandermonde matrix.  The proof uses the sparse form of Descartes'
--   rule of signs.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L132-L177
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L132-L177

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

theorem ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_det_ne_zero {m : Nat} {x : Fin m → ℝ}
    {e : Fin m → Nat} (hxpos : ∀ i, 0 < x i) (hxin : Function.Injective x)
    (hein : Function.Injective e) : (generalizedVandermonde m x e).det ≠ 0 := by sorry
