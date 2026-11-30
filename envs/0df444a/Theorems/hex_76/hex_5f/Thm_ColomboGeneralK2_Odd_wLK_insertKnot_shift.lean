-- Prove2me | Theorems.hex_76.hex_5f.Thm_ColomboGeneralK2_Odd_wLK_insertKnot_shift
-- name    : ColomboGeneralK2.Odd.wLK_insertKnot_shift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:37.060861+00:00
-- url     : https://prove2.me/theorems/765f0001-1334-5ccd-9b0e-757297a3e237
-- title:
--   Odd: w LK insert Knot shift
-- statement:
--   Left weight shifts by insertion in the shift region.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L407-L421
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L407-L421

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

theorem ColomboGeneralK2.Odd.wLK_insertKnot_shift {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) {i k : Nat}
    (x : ℝ) (h : insertPos K τ ≤ i) (hbound : i + k + 2 ≤ n) :
    wLK K i k x = wLK (insertKnot K τ) (i + 1) k x := by sorry
