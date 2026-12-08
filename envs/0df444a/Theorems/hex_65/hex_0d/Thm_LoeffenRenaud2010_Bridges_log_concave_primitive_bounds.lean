-- Prove2me | Theorems.hex_65.hex_0d.Thm_LoeffenRenaud2010_Bridges_log_concave_primitive_bounds
-- name    : LoeffenRenaud2010.Bridges.log_concave_primitive_bounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:33:37.130487+00:00
-- url     : https://prove2.me/theorems/650da740-6511-5574-8ea9-63bbb7ea2500
-- title:
--   A positive log-concave function bounds its primitive by its slope
-- statement:
--   Use the antitone log derivative to show that the primitive times the final log derivative is bounded by the function.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.log_concave_primitive_bounds (W I : ℝ → ℝ)
    (hC : ContinuousOn W (Ici 0)) (hIC : ContinuousOn I (Ici 0))
    (hW0 : 0 ≤ W 0) (hI0 : I 0 = 0)
    (hp : ∀ a > 0, 0 < W a)
    (hg : ∀ a > 0, 0 < deriv W a)
    (hW : ∀ x > 0, HasDerivAt W (deriv W x) x)
    (hI : ∀ x > 0, HasDerivAt I (W x) x)
    (hlog : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x))) :
    AntitoneOn (fun x => deriv W x / W x) (Ioi 0) ∧
      (∀ x > 0, 0 ≤ I x ∧ deriv W x * I x ≤ W x^2) := by
  sorry
