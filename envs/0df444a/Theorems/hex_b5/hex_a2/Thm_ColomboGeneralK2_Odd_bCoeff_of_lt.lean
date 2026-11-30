-- Prove2me | Theorems.hex_b5.hex_a2.Thm_ColomboGeneralK2_Odd_bCoeff_of_lt
-- name    : ColomboGeneralK2.Odd.bCoeff_of_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:48.009266+00:00
-- url     : https://prove2.me/theorems/b5a2211c-5c4c-4760-878b-3992bd71612f
-- title:
--   Odd: b Coeff of lt
-- statement:
--   `bCoeff` in the identity region.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L363-L365
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L363-L365

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.bCoeff_of_lt {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (i k : Nat)
    (h : i + k + 1 < insertPos K τ) : bCoeff K τ i k = 0 := by sorry
