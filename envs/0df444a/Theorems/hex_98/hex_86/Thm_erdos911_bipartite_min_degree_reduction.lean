-- Prove2me | Theorems.hex_98.hex_86.Thm_erdos911_bipartite_min_degree_reduction
-- name    : erdos911_bipartite_min_degree_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:47:15.569427+00:00
-- url     : https://prove2.me/theorems/98861ef8-f8fc-5d9a-a48a-e329de319f18
-- title:
--   Bipartite minimum-degree reduction for Erdos 911 (size Ramsey)
-- statement:
--   Reduces Erdos 911 to extracting a large-minimum-degree bipartite subgraph and avoiding it in two-colorings of small hosts.

import Mathlib

open Filter SimpleGraph Finset
open scoped Classical

theorem erdos911_bipartite_min_degree_reduction
    (extract : ∀ (d : ℝ), 0 < d → ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      4 * d * n ≤ (G.edgeSet.ncard : ℝ) →
      ∃ (V : Type) (B : SimpleGraph V), Finite V ∧ Nonempty V ∧ B.IsContained G ∧
        B.IsBipartite ∧ G.edgeSet.ncard ≤ 4 * B.edgeSet.ncard ∧
        ∀ v, d ≤ ((B.neighborSet v).ncard : ℝ))
    (h2 : ∃ g : ℝ → ℝ, Tendsto (fun x => g x / x) atTop atTop ∧
      ∃ D : ℝ, ∀ d ≥ D, 0 ≤ g d ∧
        ∀ (V : Type) [Finite V] [Nonempty V] (B : SimpleGraph V), B.IsBipartite →
          (∀ v, d ≤ ((B.neighborSet v).ncard : ℝ)) →
          ∀ (k : ℕ) (F : SimpleGraph (Fin k)), (F.edgeSet.ncard : ℝ) ≤ g d * B.edgeSet.ncard →
            ∃ R ≤ F, ¬ B.IsContained R ∧ ¬ B.IsContained (F \ R)) :
    ∃ f : ℝ → ℝ, Tendsto (fun x ↦ f x / x) atTop atTop ∧
      ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
        C * n ≤ (G.edgeSet.ncard : ℝ) →
          f C * G.edgeSet.ncard <
            ((sInf { m | ∃ (k : ℕ) (F : SimpleGraph (Fin k)),
              F.edgeSet.ncard = m ∧
              ∀ (R : SimpleGraph (Fin k)), R ≤ F →
                G.IsContained R ∨ G.IsContained (F \ R) } : ℕ) : ℝ) := by sorry
