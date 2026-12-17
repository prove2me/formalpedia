-- Prove2me | Theorems.hex_d4.hex_42.Thm_RandRegSparse_fulfilled_min_cut
-- name    : RandRegSparse.fulfilled_min_cut
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:32:58.932976+00:00
-- url     : https://prove2.me/theorems/d442b9b9-c662-5261-9cf1-c51e5356eae0
-- title:
--   Max-flow min-cut formula $z(G,D)=\min_S\{n-|S|+\sum_{j\in N(S)}D_j\}$ for the process-flexibility LP
-- statement:
--   Let $G$ be a process flexibility network with $n$ unit-capacity supply nodes and $n$ demand nodes, given by its edge relation $E\subseteq[n]\times[n]$, and let $D\in\mathbb R^n_{\ge0}$ be a demand vector. Write $z(G,D)$ for the value of the linear program (2.1), the maximum total demand that can be fulfilled, and for a set $S$ of supply nodes let $N(S)$ be the set of demand nodes adjacent to some node of $S$. Then
--
--   $$z(G,D)=\min_{S\subseteq[n]}\Bigl\{n-|S|+\sum_{j\in N(S)}D_j\Bigr\}.$$
--
--   The statement is split into the two inequalities: every $S$ gives an upper bound on $z(G,D)$ (weak duality), and some $S$ attains it (max-flow min-cut).
--
--   This is the max-flow min-cut theorem for the bipartite network with source arcs of capacity $1$, sink arcs of capacity $D_j$ and uncapacitated middle arcs. It converts lower bounds on the fulfilled demand into expansion properties of $G$ and is the starting point of the bottleneck analysis behind Proposition 3.5.
--
--   **Formalization Note** $z(G,D)$ is `fulfilled E D`, defined as the supremum of the LP values; for $D\ge0$ it is attained. $N(S)$ is `Finset.univ.filter (fun j => ∃ i ∈ S, E i j)` (classical decidability).
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, eq. (A.14), p. 34 (also eq. (3.9), p. 12)

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
open scoped Classical

namespace RandRegSparse

theorem fulfilled_min_cut {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ)
    (hD : ∀ j, 0 ≤ D j) :
    (∀ S : Finset (Fin n), fulfilled E D ≤
        (n : ℝ) - S.card + ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ S, E i j), D j) ∧
    ∃ S : Finset (Fin n), fulfilled E D =
        (n : ℝ) - S.card + ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ S, E i j), D j := by sorry

end RandRegSparse
