-- Prove2me | Theorems.hex_b2.hex_4b.Thm_ColomboGeneralK2_Odd_fineKnotVector_mono
-- name    : ColomboGeneralK2.Odd.fineKnotVector_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:23.470741+00:00
-- url     : https://prove2.me/theorems/b24ba3ea-1a62-43c9-888f-e0a165798026
-- title:
--   Odd: fine Knot Vector mono
-- statement:
--   The fine vector is monotone.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1267-L1276
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1267-L1276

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

theorem ColomboGeneralK2.Odd.fineKnotVector_mono {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ) :
    Monotone (fineKnotVector D x) := by sorry
