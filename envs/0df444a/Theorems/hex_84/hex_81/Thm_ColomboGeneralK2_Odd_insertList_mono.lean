-- Prove2me | Theorems.hex_84.hex_81.Thm_ColomboGeneralK2_Odd_insertList_mono
-- name    : ColomboGeneralK2.Odd.insertList_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:46.518317+00:00
-- url     : https://prove2.me/theorems/8481f5cc-952b-5a98-9dcc-7d90652a0fd9
-- title:
--   Odd: insert List mono
-- statement:
--   Inserting a whole list preserves monotonicity of the knot vector.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L637-L656
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L637-L656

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

theorem ColomboGeneralK2.Odd.insertList_mono {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (L : List ℝ) : Monotone (insertList L K) := by sorry
