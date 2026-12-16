-- Prove2me | Theorems.hex_76.hex_7f.Thm_Sublemma_Arxiv230305723_connected_split_graph_is_three_admissible
-- name    : Sublemma.Arxiv230305723.connected_split_graph_is_three_admissible
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T02:58:37.129814+00:00
-- url     : https://prove2.me/theorems/767f6537-1229-5b7f-b9ab-770da36bcc7f
-- title:
--   Connected split graphs are 3-admissible
-- statement:
--   Every finite connected split graph $G = (V, E)$ (whose vertex set partitions into a clique $K$ and an independent set $V \setminus K$) admits a spanning tree $T \subseteq G$ such that every edge of $G$ has distance at most $3$ in $T$:
--
--   $$\forall uv \in E(G),\quad d_T(u, v) \le 3.$$
--
--   In other words, every connected split graph is $3$-admissible (has a tree $3$-spanner).
-- source:
--   https://arxiv.org/abs/2303.05723 (adapted from @JeremyDevs; https://github.com/1-13rm0d/sublemma/tree/main/proofs/arxiv-2303-05723)

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace Sublemma.Arxiv230305723
theorem connected_split_graph_is_three_admissible (V : Type) [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (hsplit : ∃ K : Set V, G.IsClique K ∧ ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y) : ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x y : V, G.Adj x y → T.dist x y ≤ 3 := by sorry
end Sublemma.Arxiv230305723
