-- Prove2me | Theorems.hex_49.hex_18.Thm_ColomboGeneralK2_Odd_sampleInsertions_count_lt
-- name    : ColomboGeneralK2.Odd.sampleInsertions_count_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:06.217502+00:00
-- url     : https://prove2.me/theorems/49189c1d-c38a-40c7-8bff-214d785982f2
-- title:
--   Odd: sample Insertions count lt
-- statement:
--   The inserted copies strictly below a sample number (r : Nat) * (m - 1).
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1167-L1206
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1167-L1206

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

theorem ColomboGeneralK2.Odd.sampleInsertions_count_lt {m : Nat} (x : Fin (2 * m) → ℝ) (hx : StrictMono x)
    (r : Fin (2 * m)) :
    ((sampleInsertions x).filter (fun σ => σ < x r)).length = (r : Nat) * (m - 1) := by sorry
