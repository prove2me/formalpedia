-- Prove2me | Theorems.hex_73.hex_fd.Thm_ColomboGeneralK2_Odd_insertKnot_mono
-- name    : ColomboGeneralK2.Odd.insertKnot_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:49:24.829443+00:00
-- url     : https://prove2.me/theorems/73fd64ce-9dd4-5781-bdbf-72bce6b97451
-- title:
--   Odd: insert Knot mono
-- statement:
--   The refined knot vector is monotone whenever the original is.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L211-L241
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L211-L241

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

theorem ColomboGeneralK2.Odd.insertKnot_mono {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ) :
    Monotone (insertKnot K τ) := by sorry
