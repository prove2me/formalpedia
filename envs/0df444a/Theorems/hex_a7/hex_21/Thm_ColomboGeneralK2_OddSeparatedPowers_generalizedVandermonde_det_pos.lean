-- Prove2me | Theorems.hex_a7.hex_21.Thm_ColomboGeneralK2_OddSeparatedPowers_generalizedVandermonde_det_pos
-- name    : ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_det_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:28.23508+00:00
-- url     : https://prove2.me/theorems/a72114f8-fc8a-4f56-946f-f848aee37321
-- title:
--   Odd Separated Powers: generalized Vandermonde det pos
-- statement:
--   A generalized Vandermonde determinant is positive at positive strictly
--   increasing nodes and strictly increasing exponents.  Nonsingularity comes
--   from Descartes' rule; a straight-line deformation to geometric nodes fixes
--   the sign.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L201-L258
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddSeparatedPowers.lean#L201-L258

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

theorem ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_det_pos {m : Nat} {x : Fin m → ℝ}
    {e : Fin m → Nat} (hxpos : ∀ i, 0 < x i) (hx : StrictMono x)
    (he : StrictMono e) : 0 < (generalizedVandermonde m x e).det := by sorry
