-- Prove2me | Theorems.hex_b7.hex_19.Thm_P2M_ColomboGeneralK2_Odd_splineOn_congr__9fa8d1a71804
-- name    : P2M_ColomboGeneralK2_Odd_splineOn_congr__9fa8d1a71804
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:50:55.050662+00:00
-- url     : https://prove2.me/theorems/b719063d-afce-4ec3-b6e5-f69e67ac997c
-- title:
--   P2 M Colombo General K2 Odd spline On congr  9fa8d1a71804: P2 M Colombo General K2 Odd spline On congr  9fa8d1a71804
-- statement:
--   The B-spline recursion depends only on the clamped knot sequence, even
--   across different vector lengths.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L334-L339
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L334-L339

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

theorem P2M_ColomboGeneralK2_Odd_splineOn_congr__9fa8d1a71804 {n n' : Nat} [NeZero n] [NeZero n'] {K : Fin n → ℝ} {K' : Fin n' → ℝ}
    (h : knotAt K = knotAt K') (i k : Nat) (y : ℝ) :
    splineOn K i k y = splineOn K' i k y := by sorry

alias «ColomboGeneralK2».«Odd».«splineOn_congr'» := P2M_ColomboGeneralK2_Odd_splineOn_congr__9fa8d1a71804
