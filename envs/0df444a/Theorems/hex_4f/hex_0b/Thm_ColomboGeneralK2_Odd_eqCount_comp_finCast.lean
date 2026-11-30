-- Prove2me | Theorems.hex_4f.hex_0b.Thm_ColomboGeneralK2_Odd_eqCount_comp_finCast
-- name    : ColomboGeneralK2.Odd.eqCount_comp_finCast
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:05.345264+00:00
-- url     : https://prove2.me/theorems/4f0bd90d-45fc-40a3-a7e6-9497d0270425
-- title:
--   Odd: eq Count comp fin Cast
-- statement:
--   eqCount is stable under the Fin index shuffle.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L629-L634
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L629-L634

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

theorem ColomboGeneralK2.Odd.eqCount_comp_finCast {n m : Nat} [NeZero n] [NeZero m] (K : Fin m → ℝ) (τ : ℝ)
    (h : n = m) :
    eqCount (fun i : Fin n => K ⟨(i : Nat), by omega⟩) τ = eqCount K τ := by sorry
