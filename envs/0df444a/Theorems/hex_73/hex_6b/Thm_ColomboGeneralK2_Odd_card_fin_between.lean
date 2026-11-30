-- Prove2me | Theorems.hex_73.hex_6b.Thm_ColomboGeneralK2_Odd_card_fin_between
-- name    : ColomboGeneralK2.Odd.card_fin_between
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:50:11.427235+00:00
-- url     : https://prove2.me/theorems/736b4018-b11c-5cb5-a02f-54447b39c051
-- title:
--   Odd: card fin between
-- statement:
--   The count of finite-ordinal entries in a half-open index interval.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L876-L901
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L876-L901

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

theorem ColomboGeneralK2.Odd.card_fin_between {n a b : Nat} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter (fun i : Fin n => a ≤ (i : Nat) ∧ (i : Nat) < b)).card = b - a := by sorry
