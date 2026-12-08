-- Prove2me | Theorems.hex_5e.hex_21.Thm_LoeffenRenaud2010_Bridges_scale_primitive_kernel_right_derivative
-- name    : LoeffenRenaud2010.Bridges.scale_primitive_kernel_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:15:30.391253+00:00
-- url     : https://prove2.me/theorems/5e21027c-41dd-564b-a2a9-e69b8f13cb74
-- title:
--   The compensated primitive jump kernel has the exact right derivative
-- statement:
--   Translate the causal primitive, then differentiate both primitive terms and the compensation term within the right half-line.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_primitive_kernel_right_derivative (I W : ℝ → ℝ)
    (hI : ∀ t, HasDerivWithinAt I (W t) (Ici t) t)
    (x y c D : ℝ) (hW : HasDerivAt W D x) :
    HasDerivWithinAt (fun t => I (t+y)-I t-c*W t)
      (W (x+y)-W x-c*D) (Ici x) x := by
  sorry
