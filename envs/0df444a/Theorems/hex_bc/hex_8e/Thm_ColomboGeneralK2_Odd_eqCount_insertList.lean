-- Prove2me | Theorems.hex_bc.hex_8e.Thm_ColomboGeneralK2_Odd_eqCount_insertList
-- name    : ColomboGeneralK2.Odd.eqCount_insertList
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:58:03.09025+00:00
-- url     : https://prove2.me/theorems/bc8ece35-f39a-508f-94c6-3c09c335fe33
-- title:
--   Odd: eq Count insert List
-- statement:
--   eqCount after a list insertion counts the inserted copies of τ.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L859-L873
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L859-L873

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

theorem ColomboGeneralK2.Odd.eqCount_insertList {n : Nat} [NeZero n] (K : Fin n → ℝ) (L : List ℝ) (τ : ℝ) :
    eqCount (insertList L K) τ = eqCount K τ + (L.filter (fun σ => σ = τ)).length := by sorry
