-- Prove2me | Theorems.hex_5e.hex_23.Thm_ColomboGeneralK2_Odd_wLK_insertKnot_id
-- name    : ColomboGeneralK2.Odd.wLK_insertKnot_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:20.285759+00:00
-- url     : https://prove2.me/theorems/5e231c26-d954-5631-afd4-097292385551
-- title:
--   Odd: w LK insert Knot id
-- statement:
--   Left weight is unchanged by insertion in the identity region.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L389-L395
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L389-L395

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

theorem ColomboGeneralK2.Odd.wLK_insertKnot_id {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) {i k : Nat}
    (x : ℝ) (h : i + k + 1 < insertPos K τ) :
    wLK K i k x = wLK (insertKnot K τ) i k x := by sorry
