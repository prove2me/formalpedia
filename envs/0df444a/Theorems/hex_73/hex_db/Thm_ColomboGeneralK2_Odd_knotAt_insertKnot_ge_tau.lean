-- Prove2me | Theorems.hex_73.hex_db.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_ge_tau
-- name    : ColomboGeneralK2.Odd.knotAt_insertKnot_ge_tau
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:18.282443+00:00
-- url     : https://prove2.me/theorems/73db7cbd-5670-4a50-bd64-62a5279d1fda
-- title:
--   Odd: knot At insert Knot ge tau
-- statement:
--   Knots of the refined vector at or above the insertion position are `≥ τ`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L198-L208
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L198-L208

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

theorem ColomboGeneralK2.Odd.knotAt_insertKnot_ge_tau {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hj : insertPos K τ ≤ j) (hjle : j ≤ n) :
    τ ≤ knotAt (insertKnot K τ) j := by sorry
