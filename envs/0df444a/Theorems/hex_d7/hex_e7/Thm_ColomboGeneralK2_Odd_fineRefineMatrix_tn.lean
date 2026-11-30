-- Prove2me | Theorems.hex_d7.hex_e7.Thm_ColomboGeneralK2_Odd_fineRefineMatrix_tn
-- name    : ColomboGeneralK2.Odd.fineRefineMatrix_tn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:04.341195+00:00
-- url     : https://prove2.me/theorems/d7e74f21-df05-563b-9b94-98870123bf25
-- title:
--   Odd: fine Refine Matrix tn
-- statement:
--   The transpose of the refinement matrix is totally nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1598-L1621
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1598-L1621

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

theorem ColomboGeneralK2.Odd.fineRefineMatrix_tn {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ) :
    IsTotallyNonnegative (fineRefineMatrix D x) := by sorry
