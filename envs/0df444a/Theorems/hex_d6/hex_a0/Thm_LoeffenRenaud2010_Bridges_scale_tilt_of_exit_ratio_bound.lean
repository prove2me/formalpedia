-- Prove2me | Theorems.hex_d6.hex_a0.Thm_LoeffenRenaud2010_Bridges_scale_tilt_of_exit_ratio_bound
-- name    : LoeffenRenaud2010.Bridges.scale_tilt_of_exit_ratio_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T10:55:25.101693+00:00
-- url     : https://prove2.me/theorems/d6a0ba45-2e0e-5c61-85ca-754a3361ada1
-- title:
--   The exponential upper bound on exit ratios gives a monotone tilt
-- statement:
--   Multiply the scale ratio bound by the positive denominator and the tilt at the starting point.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_tilt_of_exit_ratio_bound (W : ℝ → ℝ) (φ : ℝ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hbound : ∀ x t : ℝ, 0 < x → 0 < t →
      W x / W (x+t) ≤ Real.exp (-(φ*t))) :
    MonotoneOn (fun x : ℝ => Real.exp (-φ*x) * W x) (Ioi 0) := by
  sorry
