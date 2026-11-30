-- Prove2me | Theorems.hex_b8.hex_e4.Thm_NullConeGravity_weyl_relation_of_strong_cutoff_limit
-- name    : NullConeGravity.weyl_relation_of_strong_cutoff_limit
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T00:49:40.101211+00:00
-- url     : https://prove2.me/theorems/b8e465a5-b3b4-5864-90f9-3f41b5029ca7
-- title:
--   Weyl or clock-commutation relation from strong cutoff recovery
-- statement:
--   Suppose two families of contractions converge strongly to bounded operators. If their phase-commutation defect tends to zero on each fixed vector, the limiting operators satisfy the phase relation.
-- source:
--   https://arxiv.org/html/2611.34924v1#S4.E20

import Mathlib

open Filter
open scoped Topology InnerProductSpace

theorem NullConeGravity.weyl_relation_of_strong_cutoff_limit {I H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] {f : Filter I} [f.NeBot]
    (A B : I → H →L[ℂ] H) (A₀ B₀ : H →L[ℂ] H) (phase : ℂ)
    (boundA : ∀ i, ‖A i‖ ≤ 1) (boundB : ∀ i, ‖B i‖ ≤ 1)
    (hA : ∀ x, Tendsto (fun i => A i x) f (𝓝 (A₀ x)))
    (hB : ∀ x, Tendsto (fun i => B i x) f (𝓝 (B₀ x)))
    (defect : ∀ x, Tendsto (fun i => A i (B i x) - phase • B i (A i x)) f (𝓝 0)) :
    ∀ x, A₀ (B₀ x) = phase • B₀ (A₀ x) := by
  sorry
