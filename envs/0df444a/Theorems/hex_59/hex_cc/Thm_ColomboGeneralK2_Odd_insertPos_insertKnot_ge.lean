-- Prove2me | Theorems.hex_59.hex_cc.Thm_ColomboGeneralK2_Odd_insertPos_insertKnot_ge
-- name    : ColomboGeneralK2.Odd.insertPos_insertKnot_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:55.029538+00:00
-- url     : https://prove2.me/theorems/59ccbf35-78f5-5442-8d92-0f5b5ea56f87
-- title:
--   Odd: insert Pos insert Knot ge
-- statement:
--   Inserting a value ≥ τ leaves insertPos unchanged.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L731-L793
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L731-L793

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

theorem ColomboGeneralK2.Odd.insertPos_insertKnot_ge {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (σ τ : ℝ) (hτσ : τ ≤ σ) :
    insertPos (insertKnot K σ) τ = insertPos K τ := by sorry
