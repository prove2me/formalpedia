-- Prove2me | Theorems.hex_72.hex_dc.Thm_ColomboGeneralK2_Odd_wRK_insertKnot_id
-- name    : ColomboGeneralK2.Odd.wRK_insertKnot_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:48.874147+00:00
-- url     : https://prove2.me/theorems/72dc7bd8-aa7f-4f81-af63-65077c32cc33
-- title:
--   Odd: w RK insert Knot id
-- statement:
--   Right weight is unchanged by insertion in the identity region.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L398-L404
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L398-L404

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

theorem ColomboGeneralK2.Odd.wRK_insertKnot_id {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) {i k : Nat}
    (x : ℝ) (h : i + k + 2 < insertPos K τ) :
    wRK K i k x = wRK (insertKnot K τ) i k x := by sorry
