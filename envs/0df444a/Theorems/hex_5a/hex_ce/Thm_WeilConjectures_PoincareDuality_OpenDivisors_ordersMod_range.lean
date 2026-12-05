-- Prove2me | Theorems.hex_5a.hex_ce.Thm_WeilConjectures_PoincareDuality_OpenDivisors_ordersMod_range
-- name    : WeilConjectures.PoincareDuality.OpenDivisors.ordersMod_range
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:22.766647+00:00
-- url     : https://prove2.me/theorems/5acea740-7c3d-5eb1-be46-e7dfbc90c041
-- title:
--   Divisors of functions modulo n are the divisors of degree zero
-- statement:
--   For $n$ invertible in $K$, the image of `ordersMod c n` is the set of divisors modulo $n$ of degree $0$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ab.hex_43.Def_WeilConjectures_PoincareDuality_CurveDualityDivisorMod

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.OpenDivisors
open CategoryTheory AlgebraicGeometry AlgebraicCurve FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.KummerRows
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]

theorem WeilConjectures.PoincareDuality.OpenDivisors.ordersMod_range (n : ℕ) [NeZero n] (hn : (n : K) ≠ 0) :
    (ordersMod c n).range = (sumCoeffs (Points c) (ZMod n)).ker := by sorry
