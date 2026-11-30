-- Prove2me | Theorems.hex_a2.hex_b2.Thm_ColomboGeneralK2_Odd_insertList_nil_knotAt
-- name    : ColomboGeneralK2.Odd.insertList_nil_knotAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:50:37.422809+00:00
-- url     : https://prove2.me/theorems/a2b2690b-e4d4-4c30-a5fa-2eb4b7aad6b2
-- title:
--   Odd: insert List nil knot At
-- statement:
--   The empty insertion does not change the clamped knots.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L218-L222
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L218-L222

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

theorem ColomboGeneralK2.Odd.insertList_nil_knotAt {n : Nat} [NeZero n] (K : Fin n → ℝ) :
    knotAt (insertList [] K) = knotAt K := by sorry
