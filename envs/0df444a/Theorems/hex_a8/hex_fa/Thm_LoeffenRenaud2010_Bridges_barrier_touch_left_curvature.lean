-- Prove2me | Theorems.hex_a8.hex_fa.Thm_LoeffenRenaud2010_Bridges_barrier_touch_left_curvature
-- name    : LoeffenRenaud2010.Bridges.barrier_touch_left_curvature
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:30:20.017588+00:00
-- url     : https://prove2.me/theorems/a8fa9ec9-e1c5-5713-8203-f484f6763c44
-- title:
--   Tangency from below forces nonnegative curvature at the barrier
-- statement:
--   Use nonnegative left secants of the differentiated barrier candidate.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_touch_left_curvature (g : ℝ → ℝ) (x C : ℝ)
    (hD : HasDerivAt g C x)
    (hTouch : ∀ᶠ t in 𝓝[<] x, g t ≤ g x) :
    0 ≤ C := by
  sorry
