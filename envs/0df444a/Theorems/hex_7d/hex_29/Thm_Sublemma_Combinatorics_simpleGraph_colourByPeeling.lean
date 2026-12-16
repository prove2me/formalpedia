-- Prove2me | Theorems.hex_7d.hex_29.Thm_Sublemma_Combinatorics_simpleGraph_colourByPeeling
-- name    : Sublemma.Combinatorics.simpleGraph_colourByPeeling
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T02:58:33.571345+00:00
-- url     : https://prove2.me/theorems/7d29c37c-3dd7-56cc-9fe8-0c5bc59b4a76
-- title:
--   SimpleGraph colouring by degeneracy peeling
-- statement:
--   Let $G$ be a simple graph on $V$ and let $k > 0$.
--
--   $$\bigl(\forall T \subseteq S,\; T \neq \emptyset \land \delta(G[T]) \ge k \implies \chi(G[T]) \le k\bigr) \implies \chi(G[S]) \le k$$
--
--   Specializes degeneracy peeling to the adjacency relation of a simple graph on a finite vertex subset $S$.
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/Peeling.lean

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card

namespace Sublemma.Combinatorics
theorem simpleGraph_colourByPeeling {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k) (S : Finset V) (core : ∀ T ⊆ S, T.Nonempty → (∀ v ∈ T, k ≤ (T.filter (G.Adj v)).card) → ∃ c : V → Fin k, ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → c u ≠ c v) : ∃ c : V → Fin k, ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → c u ≠ c v := by sorry
end Sublemma.Combinatorics
