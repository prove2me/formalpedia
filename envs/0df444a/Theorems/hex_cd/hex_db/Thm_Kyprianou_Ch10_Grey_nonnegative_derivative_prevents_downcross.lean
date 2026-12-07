-- Prove2me | Theorems.hex_cd.hex_db.Thm_Kyprianou_Ch10_Grey_nonnegative_derivative_prevents_downcross
-- name    : Kyprianou.Ch10.Grey.nonnegative_derivative_prevents_downcross
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T10:20:10.255393+00:00
-- url     : https://prove2.me/theorems/cddb1888-6a9a-54d8-8611-d44f9288b82d
-- title:
--   A nonnegative derivative prevents downcrossing a strip
-- statement:
--   Reverse the spatial sign, use the actual strip-crossing interval, and apply the derivative monotonicity theorem there.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option autoImplicit false
open Set Filter
open scoped Topology

/-- An ODE whose derivative is nonnegative in a strip cannot traverse
the strip downwards, even if the path leaves it at other times. -/

theorem Kyprianou.Ch10.Grey.nonnegative_derivative_prevents_downcross (f d : ℝ → ℝ) {T a b : ℝ}
    (hT : 0 ≤ T) (hf : ContinuousOn f (Icc 0 T))
    (hd : ∀ r ∈ Ioo (0 : ℝ) T, HasDerivAt f (d r) r)
    (hpos : ∀ r ∈ Ioo (0 : ℝ) T, f r ∈ Icc a b → 0 ≤ d r)
    (hab : a < b) (hstart : b ≤ f 0) : a < f T := by sorry
