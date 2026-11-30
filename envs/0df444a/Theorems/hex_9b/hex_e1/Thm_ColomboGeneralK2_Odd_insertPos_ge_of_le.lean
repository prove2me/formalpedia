-- Prove2me | Theorems.hex_9b.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_ge_of_le
-- name    : ColomboGeneralK2.Odd.insertPos_ge_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:13.905978+00:00
-- url     : https://prove2.me/theorems/9be1acac-486f-44a9-8e65-4108440a3418
-- title:
--   Odd: insert Pos ge of le
-- statement:
--   Knots at positions `≥ insertPos` are `≥ τ`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L141-L146
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L141-L146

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

theorem ColomboGeneralK2.Odd.insertPos_ge_of_le {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {i : Fin n} (hi : insertPos K τ ≤ (i : Nat)) : τ ≤ K i := by sorry
