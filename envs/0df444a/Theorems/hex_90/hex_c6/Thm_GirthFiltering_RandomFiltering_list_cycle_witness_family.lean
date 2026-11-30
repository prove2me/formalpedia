-- Prove2me | Theorems.hex_90.hex_c6.Thm_GirthFiltering_RandomFiltering_list_cycle_witness_family
-- name    : GirthFiltering.RandomFiltering.list_cycle_witness_family
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:08.116191+00:00
-- url     : https://prove2.me/theorems/90c6452d-716e-48b8-bb73-50f77846449e
-- title:
--   Polynomially many heavy edge sets hit every cycle
-- statement:
--   Let $L$ be a list multigraph with $m$ records of positive weight and $n$ incident vertices, and let $g>0$ be a lower bound for the weight of every cycle of $L$. Then there is a family $\mathcal K$ of sets of edge positions with
--   $$|\mathcal K|\le 2mn(2m+1),$$
--   such that every $S\in\mathcal K$ has total weight at least $g$, and every cycle of $L$ contains (the positions of) some $S\in\mathcal K$.
--
--   This is the combinatorial heart of the upper bound in Theorem 3.1: between two vertices there is at most one simple path of weight below $g/2$, so every cycle contains an edge sequence $P_1e_1$ or $P_1e_1P_2e_2$ of weight at least $g$, determined by a start vertex and one or two oriented edges.
-- source:
--   Yablon, Approximating the Girth of an Undirected, Weighted Graph for Larger Approximation Factors (STOC 2027 submission #59), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/59.pdf, Section 3.1, proof of the upper bound of Theorem 3.1, pp. 5-6

import Definitions.hex_22.hex_c6.Def_GirthFiltering_RandomFiltering_ListGraph
open scoped ENNReal

namespace GirthFiltering.RandomFiltering

theorem list_cycle_witness_family (L : List ActiveEdge)
    (hpos : ∀ e ∈ L, 0 < e.weight) (g : ℝ) (hg : 0 < g)
    (hgirth : ∀ C : ListCycle L, g ≤ listWeight (cycleEdges C)) :
    ∃ K : Finset (Finset (Fin L.length)),
      (K.card : ℝ) ≤ 2 * (L.length : ℝ) * ((listVertices L).card : ℝ) * (2 * (L.length : ℝ) + 1) ∧
      (∀ S ∈ K, g ≤ ∑ i ∈ S, (L.get i).weight) ∧
      ∀ C : ListCycle L, ∃ S ∈ K, ∀ i ∈ S, ∃ j, C.edge j = i := by sorry

end GirthFiltering.RandomFiltering
