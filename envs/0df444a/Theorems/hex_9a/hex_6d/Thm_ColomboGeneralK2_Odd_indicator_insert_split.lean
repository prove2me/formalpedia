-- Prove2me | Theorems.hex_9a.hex_6d.Thm_ColomboGeneralK2_Odd_indicator_insert_split
-- name    : ColomboGeneralK2.Odd.indicator_insert_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:13.752859+00:00
-- url     : https://prove2.me/theorems/9a6d289a-2bc0-4f41-8170-e016fdf5ac2b
-- title:
--   Odd: indicator insert split
-- statement:
--   Splitting a half-open interval at an inserted knot, with the degenerate
--   collapses on either side handled by the zero-divisor convention.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L270-L278
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L270-L278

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

theorem ColomboGeneralK2.Odd.indicator_insert_split (a b τ y : ℝ) (haτ : a < τ) (hτb : τ ≤ b) :
    (if a ≤ y ∧ y < b then (1 : ℝ) else 0) =
      1 * (if a ≤ y ∧ y < τ then 1 else 0)
      + (if b = τ then 0 else 1) * (if τ ≤ y ∧ y < b then 1 else 0) := by sorry
