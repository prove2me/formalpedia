-- Prove2me | Theorems.hex_6c.hex_c8.Thm_ExoticFour_exists_compact_infinitely_many_exotic
-- name    : ExoticFour.exists_compact_infinitely_many_exotic
-- status  : Open
-- author  : @LG
-- created : 2026-12-05T22:14:40.369169+00:00
-- url     : https://prove2.me/theorems/6cc893a4-deae-554c-b373-01e758ff43ab
-- title:
--   Some compact smooth $4$-manifold admits infinitely many exotic smooth structures
-- statement:
--   There exists a nonempty compact smooth $4$-manifold $M$ that admits infinitely many exotic smooth structures: a family of smooth $4$-manifolds $(X_n)_{n \in \mathbb{N}}$ such that each $X_n$ is homeomorphic to $M$, no $X_n$ is diffeomorphic to $M$, and $X_m$ is not diffeomorphic to $X_n$ whenever $m \neq n$.
--
--   In the literature $M$ is realized by Fintushel--Stern knot surgery on a simply connected elliptic surface such as the K3 surface; this milestone asserts only the existence of such an $M$, with no identification of it.
-- source:
--   Fintushel--Stern, Knots, links, and 4-manifolds, Invent. Math. 134 (1998), pp. 363-400, https://doi.org/10.1007/s002220050272 - knot surgery on a simply connected elliptic surface (e.g. K3, $E(2)$) along infinitely many knots with distinct Alexander polynomials yields pairwise non-diffeomorphic manifolds homeomorphic to $E(2)$; existence corollary, no specific manifold named in the statement.

import Mathlib

open scoped Manifold ContDiff
open Metric

namespace ExoticFour

theorem exists_compact_infinitely_many_exotic :
    ∃ (M : Type) (_ : TopologicalSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
      (_ : IsManifold (𝓡 4) ∞ M),
      Nonempty M ∧ CompactSpace M ∧
      ∃ (X : ℕ → Type) (_ : ∀ n, TopologicalSpace (X n))
        (_ : ∀ n, ChartedSpace (EuclideanSpace ℝ (Fin 4)) (X n))
        (_ : ∀ n, IsManifold (𝓡 4) ∞ (X n)),
        (∀ n, Nonempty (X n ≃ₜ M)) ∧
        (∀ n, IsEmpty (X n ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ M)) ∧
        ∀ m n, m ≠ n → IsEmpty (X m ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X n) := by
  sorry

end ExoticFour
