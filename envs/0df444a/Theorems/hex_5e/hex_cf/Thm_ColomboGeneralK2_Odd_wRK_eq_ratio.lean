-- Prove2me | Theorems.hex_5e.hex_cf.Thm_ColomboGeneralK2_Odd_wRK_eq_ratio
-- name    : ColomboGeneralK2.Odd.wRK_eq_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:44.034551+00:00
-- url     : https://prove2.me/theorems/5ecfc1f7-6908-4928-985d-e4742ce5c75d
-- title:
--   Odd: w RK eq ratio
-- statement:
--   The right weight as a bare ratio (zero-denominator is zero).
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L447-L451
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L447-L451

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.wRK_eq_ratio {n : Nat} [NeZero n] (K : Fin n → ℝ) (i k : Nat) (x : ℝ) :
    wRK K i k x =
      (knotAt K (i + k + 2) - x) / (knotAt K (i + k + 2) - knotAt K (i + 1)) := by sorry
