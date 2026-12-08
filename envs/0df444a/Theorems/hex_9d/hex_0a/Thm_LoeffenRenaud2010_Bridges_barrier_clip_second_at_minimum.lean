-- Prove2me | Theorems.hex_9d.hex_0a.Thm_LoeffenRenaud2010_Bridges_barrier_clip_second_at_minimum
-- name    : LoeffenRenaud2010.Bridges.barrier_clip_second_at_minimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T12:54:10.633251+00:00
-- url     : https://prove2.me/theorems/9d0a11f4-2733-534b-8d8d-42fb03e04de7
-- title:
--   Clipping at a minimum unit slope preserves zero second derivative
-- statement:
--   The derivative has a local minimum at the tangent barrier, so its derivative is zero and matches the constant exterior slope.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_clip_second_at_minimum (g : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (htan : HasDerivAt g 1 b) (hD : ∀ t > 0, t < b → DifferentiableAt ℝ g t)
    (h2 : DifferentiableAt ℝ (deriv g) b)
    (hmin : ∀ᶠ t in 𝓝 b, 1 ≤ deriv g t) :
    let v := fun t => if t ≤ b then g t else t-b+g b
    iteratedDeriv 2 g b=0 ∧ iteratedDeriv 2 v b=0 := by
  sorry
