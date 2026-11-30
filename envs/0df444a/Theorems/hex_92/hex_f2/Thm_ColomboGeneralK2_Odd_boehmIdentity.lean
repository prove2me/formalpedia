-- Prove2me | Theorems.hex_92.hex_f2.Thm_ColomboGeneralK2_Odd_boehmIdentity
-- name    : ColomboGeneralK2.Odd.boehmIdentity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:01.855449+00:00
-- url     : https://prove2.me/theorems/92f24f46-f4ac-5c3e-a3c1-3457ddafd8d0
-- title:
--   Odd: boehm Identity
-- statement:
--   Boehm's knot-insertion identity: every degree-`k` spline on `K` is a
--   convex combination of two degree-`k` splines on `insertKnot K τ`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L828-L853
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L828-L853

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

theorem ColomboGeneralK2.Odd.boehmIdentity {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ)
    (i k : Nat) (x : ℝ) (hbound : i + k + 2 ≤ n) :
    splineOn K i k x = aCoeff K τ i k * splineOn (insertKnot K τ) i k x
      + bCoeff K τ i k * splineOn (insertKnot K τ) (i + 1) k x := by sorry
