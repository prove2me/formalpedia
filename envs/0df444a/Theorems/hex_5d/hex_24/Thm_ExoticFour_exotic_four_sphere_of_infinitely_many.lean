-- Prove2me | Theorems.hex_5d.hex_24.Thm_ExoticFour_exotic_four_sphere_of_infinitely_many
-- name    : ExoticFour.exotic_four_sphere_of_infinitely_many
-- status  : Proved
-- author  : @LG
-- created : 2026-12-05T22:14:50.569365+00:00
-- url     : https://prove2.me/theorems/5d244ba6-8d4e-57ec-9ffe-fea0031c8563
-- title:
--   The conjecture implies an exotic smooth $4$-sphere exists
-- statement:
--   Assume that every nonempty smooth $4$-manifold $M$ admits an exotic smooth structure: some smooth $4$-manifold $Y$ homeomorphic to $M$ but not diffeomorphic to $M$. Then there exists an exotic smooth $4$-sphere: a smooth $4$-manifold $M$ homeomorphic to the unit sphere $S^4 \subset \mathbb{R}^5$ but not diffeomorphic to it (with its standard smooth structure).
--
--   In particular, the conjecture of this mission is incompatible with the smooth $4$-dimensional Poincar\'e conjecture: they cannot both be true.
-- source:
--   Reduction; the conclusion is the negation of the smooth 4-dimensional Poincare conjecture in its "no exotic $S^4$" form (platform theorem SmoothPoincare4.no_exotic_smooth_four_sphere, mission "Smooth 4-dimensional Poincare conjecture"). The implication is the $S^4$ instance of the conjecture.

import Mathlib

open scoped Manifold ContDiff
open Metric

namespace ExoticFour

theorem exotic_four_sphere_of_infinitely_many
    (h : ∀ (M : Type) (_ : TopologicalSpace M)
           (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
           (_ : IsManifold (𝓡 4) ∞ M), Nonempty M →
         ∃ (Y : Type) (_ : TopologicalSpace Y)
           (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y)
           (_ : IsManifold (𝓡 4) ∞ Y),
           Nonempty (Y ≃ₜ M) ∧ IsEmpty (Y ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ M)) :
    ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
      (_ : IsManifold (𝓡 4) ∞ M),
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
      IsEmpty (M ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  sorry

end ExoticFour
