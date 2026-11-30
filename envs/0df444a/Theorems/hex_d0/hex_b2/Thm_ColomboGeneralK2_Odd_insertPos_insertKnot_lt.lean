-- Prove2me | Theorems.hex_d0.hex_b2.Thm_ColomboGeneralK2_Odd_insertPos_insertKnot_lt
-- name    : ColomboGeneralK2.Odd.insertPos_insertKnot_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:52.751463+00:00
-- url     : https://prove2.me/theorems/d0b20cd8-f3bf-5c44-856c-ece4cd3c651d
-- title:
--   Odd: insert Pos insert Knot lt
-- statement:
--   Inserting a value strictly below τ increases insertPos by one.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L659-L728
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L659-L728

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

theorem ColomboGeneralK2.Odd.insertPos_insertKnot_lt {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (σ τ : ℝ) (hστ : σ < τ) :
    insertPos (insertKnot K σ) τ = insertPos K τ + 1 := by sorry
