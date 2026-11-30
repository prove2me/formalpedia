-- Prove2me | Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
-- name    : ColomboGeneralK2.Odd.knotAt_insertKnot_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:46:51.603473+00:00
-- url     : https://prove2.me/theorems/636448a2-a83a-541f-a2e6-0686a1e46906
-- title:
--   Odd: knot At insert Knot gt
-- statement:
--   Accessing the refined vector above the insertion position.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L170-L178
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L170-L178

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

theorem ColomboGeneralK2.Odd.knotAt_insertKnot_gt {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) {j : Nat}
    (hj : insertPos K τ < j) (hjle : j ≤ n) :
    knotAt (insertKnot K τ) j = knotAt K (j - 1) := by sorry
