-- Prove2me | Theorems.hex_6c.hex_4a.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_sparse_nash_iff
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.sparse_nash_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:48:12.417505+00:00
-- url     : https://prove2.me/theorems/6c4a06cf-44ca-5712-a75a-545df370cb23
-- title:
--   Exact Nash equilibria of sparse answers via expected path costs
-- statement:
--   Let $G$ be a linear network congestion game and let $a$ assign to each player $i$ a list of entries $(P,p)$ in which every $P$ is (the index list of) a simple $s_i$–$t_i$ path, every $p\ge0$, and the weights of each player sum to $1$. For an edge $e$ and players $i\ne j$ let
--   $$\mu_j(e)=\sum_{(P,p)\in a_j,\ e\in P}p,\qquad w_i(e)=\alpha_e\Big(1+\sum_{j\ne i}\mu_j(e)\Big).$$
--   Then the mixed profile induced by $a$ (grouping entries by edge sets) is an exact mixed Nash equilibrium (Definition 2.6) if and only if for every player $i$ and every simple $s_i$–$t_i$ path $Q$,
--   $$\sum_{(P,p)\in a_i} p\sum_{e\in P} w_i(e)\ \le\ \sum_{e\in Q} w_i(e).$$
--
--   This is the standard reformulation: in a linear congestion game the expected cost of a pure path against the other players' mixed strategies is linear in the edge-usage probabilities.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem sparse_nash_iff (G : Network) (a : SparseAnswer G)
    (ha : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1) :
    NetworkNash G (sparseProfile G a) ↔
      ∀ (i : Fin G.players) (es : List (Fin G.edges)), IsPath G i es →
        ((a i).map fun en => en.2 * (en.1.map fun e => eA (dataOf G) e *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum)).sum).sum ≤
        (es.map fun e => eA (dataOf G) e.val *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e.val ∈ f.1 then f.2 else 0).sum)).sum := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
