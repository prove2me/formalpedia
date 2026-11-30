-- Prove2me | Theorems.hex_cd.hex_f1.Thm_ColomboGeneralK2_Odd_wRK_insertKnot_shift
-- name    : ColomboGeneralK2.Odd.wRK_insertKnot_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:39.07521+00:00
-- url     : https://prove2.me/theorems/cdf1f288-3b99-571b-8149-5a01d68f93cf
-- title:
--   Odd: w RK insert Knot shift
-- statement:
--   Right weight shifts by insertion in the shift region.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L424-L438
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L424-L438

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

theorem ColomboGeneralK2.Odd.wRK_insertKnot_shift {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) {i k : Nat}
    (x : ℝ) (h : insertPos K τ ≤ i) (hbound : i + k + 3 ≤ n) :
    wRK K i k x = wRK (insertKnot K τ) (i + 1) k x := by sorry
