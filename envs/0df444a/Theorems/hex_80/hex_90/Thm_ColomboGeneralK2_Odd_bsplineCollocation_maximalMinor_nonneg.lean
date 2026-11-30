-- Prove2me | Theorems.hex_80.hex_90.Thm_ColomboGeneralK2_Odd_bsplineCollocation_maximalMinor_nonneg
-- name    : ColomboGeneralK2.Odd.bsplineCollocation_maximalMinor_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:41.885854+00:00
-- url     : https://prove2.me/theorems/80909a9c-873a-4148-bd42-446e5c5a6583
-- title:
--   Odd: bspline Collocation maximal Minor nonneg
-- statement:
--   Every maximal minor of the paper B-spline collocation matrix is nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1651-L1664
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1651-L1664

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

theorem ColomboGeneralK2.Odd.bsplineCollocation_maximalMinor_nonneg
    {m : Nat} (D : TwoFanData m) (hm : 3 ≤ m)
    (x : Fin (2 * m) → ℝ) (hx : StrictMono x)
    (hinside : SamplesInsideAnchors D x)
    (cols : Fin (2 * m) ↪o Fin (3 * m - 1)) :
    0 ≤ matrixMinor (bsplineCollocation D x)
      (OrderEmbedding.id _) cols := by sorry
