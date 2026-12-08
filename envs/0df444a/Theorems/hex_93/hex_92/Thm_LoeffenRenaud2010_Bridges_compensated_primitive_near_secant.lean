-- Prove2me | Theorems.hex_93.hex_92.Thm_LoeffenRenaud2010_Bridges_compensated_primitive_near_secant
-- name    : LoeffenRenaud2010.Bridges.compensated_primitive_near_secant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:27:19.2836+00:00
-- url     : https://prove2.me/theorems/9392a5f3-6ef3-5c25-b375-afc1b938f2c9
-- title:
--   Small compensated jumps have quadratically bounded primitive secants
-- statement:
--   The derivative is the quadratic Taylor remainder of the scale function; the mean-value theorem transfers the bound to the secant.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.compensated_primitive_near_secant (I W : ℝ → ℝ) (a b M x z y : ℝ)
    (hM : 0 ≤ M) (hxz : x < z) (hy : y < 0)
    (hlo : a ≤ x+y) (hhi : z ≤ b)
    (hI : ∀ t ∈ Icc a b, HasDerivAt I (W t) t)
    (hW : ∀ t ∈ Icc a b, DifferentiableAt ℝ W t)
    (hLip : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |deriv W t-deriv W u| ≤ M*|t-u|) :
    ‖slope (fun t => I (t+y)-I t-y*W t) x z‖ ≤ M*y^2 := by
  sorry
