-- Prove2me | Theorems.hex_6a.hex_ea.Thm_ColomboGeneralK2_Odd_insertPos_add_eqCount_le_insertPos
-- name    : ColomboGeneralK2.Odd.insertPos_add_eqCount_le_insertPos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:58:07.490486+00:00
-- url     : https://prove2.me/theorems/6aea8ae1-fc5b-5ce9-87c0-4a8d6f6f5a1f
-- title:
--   Odd: insert Pos add eq Count le insert Pos
-- statement:
--   Values up to σ (inclusive) all count as strictly below a larger τ.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1098-L1126
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1098-L1126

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

theorem ColomboGeneralK2.Odd.insertPos_add_eqCount_le_insertPos {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (σ τ : ℝ) (hστ : σ < τ) :
    insertPos K σ + eqCount K σ ≤ insertPos K τ := by sorry
