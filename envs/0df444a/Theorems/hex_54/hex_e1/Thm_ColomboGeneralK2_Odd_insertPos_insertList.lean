-- Prove2me | Theorems.hex_54.hex_e1.Thm_ColomboGeneralK2_Odd_insertPos_insertList
-- name    : ColomboGeneralK2.Odd.insertPos_insertList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:58:12.459041+00:00
-- url     : https://prove2.me/theorems/54e19162-e65d-4c3c-8fff-ca4692df5f45
-- title:
--   Odd: insert Pos insert List
-- statement:
--   insertPos after a list insertion counts the inserted values below τ.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L796-L812
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L796-L812

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.insertPos_insertList {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (L : List ℝ) (τ : ℝ) :
    insertPos (insertList L K) τ = insertPos K τ + (L.filter (fun σ => σ < τ)).length := by sorry
