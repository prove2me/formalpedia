-- Prove2me | Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
-- name    : ColomboGeneralK2.Odd.knotAt_insertKnot_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:03.838133+00:00
-- url     : https://prove2.me/theorems/a84e150a-928e-434d-9b2b-520a50041e1f
-- title:
--   Odd: knot At insert Knot eq
-- statement:
--   The refined vector carries `τ` at the insertion position.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L163-L167
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L163-L167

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

theorem ColomboGeneralK2.Odd.knotAt_insertKnot_eq {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) :
    knotAt (insertKnot K τ) (insertPos K τ) = τ := by sorry
