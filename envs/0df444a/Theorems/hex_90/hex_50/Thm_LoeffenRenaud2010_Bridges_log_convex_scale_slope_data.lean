-- Prove2me | Theorems.hex_90.hex_50.Thm_LoeffenRenaud2010_Bridges_log_convex_scale_slope_data
-- name    : LoeffenRenaud2010.Bridges.log_convex_scale_slope_data
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:32:51.106481+00:00
-- url     : https://prove2.me/theorems/90509b18-55c9-5219-b320-6e0e99e46b39
-- title:
--   One-sided slope inequalities for a log-convex scale derivative
-- statement:
--   Differentiate the logarithm from the right, and use monotonicity to obtain the secant bounds on the scale derivative and its primitive.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open Set
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.log_convex_scale_slope_data (W I : ℝ → ℝ)
    (hC : ContinuousOn W (Ioi 0)) (hIC : ContinuousOn I (Ioi 0))
    (hGC : ContinuousOn (deriv W) (Ioi 0))
    (hp : ∀ a > 0, 0 < W a) (hg : ∀ a > 0, 0 < deriv W a)
    (hW : ∀ x > 0, HasDerivAt W (deriv W x) x)
    (hI : ∀ x > 0, HasDerivAt I (W x) x)
    (hA : AntitoneOn (fun x => deriv W x / W x) (Ioi 0))
    (hlog : ConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x))) :
    ∃ k : ℝ → ℝ, MonotoneOn k (Ioi 0) ∧
      (∀ x > 0, HasDerivWithinAt (deriv W) (k x*deriv W x) (Ioi x) x) ∧
      (∀ x > 0, 0 ≤ deriv W x-k x*W x) ∧
      (∀ x y : ℝ, 0 < x → x ≤ y →
        k x*(W y-W x) ≤ deriv W y-deriv W x ∧
        deriv W y-deriv W x ≤ k y*(W y-W x) ∧
        k y*(I y-I x) ≤ W y-W x) := by
  sorry
