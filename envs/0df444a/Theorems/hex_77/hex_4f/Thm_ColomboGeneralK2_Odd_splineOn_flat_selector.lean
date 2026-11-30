-- Prove2me | Theorems.hex_77.hex_4f.Thm_ColomboGeneralK2_Odd_splineOn_flat_selector
-- name    : ColomboGeneralK2.Odd.splineOn_flat_selector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:21.505423+00:00
-- url     : https://prove2.me/theorems/774fc3ba-2ccd-5ea2-8a93-be147acfc8c5
-- title:
--   Odd: spline On flat selector
-- statement:
--   At a fixed flat block of knots equal to `τ` (with strictly smaller/larger
--   neighbors), the degree-`k` B-spline is a single selector: it is `1` exactly at
--   window `b - k` and `0` elsewhere.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L62-L119
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L62-L119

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

theorem ColomboGeneralK2.Odd.splineOn_flat_selector {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (k : Nat) {a b : Nat} (hab : a ≤ b) (hbn : b + 1 < n) (hbk : k ≤ b - a)
    (hflat : ∀ j, a ≤ j → j ≤ b → knotAt K j = τ)
    (hleft : knotAt K (a - 1) < τ) (hright : τ < knotAt K (b + 1)) :
    ∀ i : Nat, i + k + 1 ≤ n → splineOn K i k τ = if i = b - k then 1 else 0 := by sorry
