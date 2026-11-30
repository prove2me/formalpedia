-- Prove2me | Theorems.hex_68.hex_68.Thm_ColomboGeneralK2_Odd_insertList_cons_knotAt
-- name    : ColomboGeneralK2.Odd.insertList_cons_knotAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:50:36.931404+00:00
-- url     : https://prove2.me/theorems/68683352-408f-40ed-ac3c-9bebdacc4928
-- title:
--   Odd: insert List cons knot At
-- statement:
--   The recursive insertion list agrees with the one-step insertion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L278-L291
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L278-L291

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

theorem ColomboGeneralK2.Odd.insertList_cons_knotAt {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (L' : List ℝ) :
    knotAt (insertList (τ :: L') K) = knotAt (insertList L' (insertKnot K τ)) := by sorry
