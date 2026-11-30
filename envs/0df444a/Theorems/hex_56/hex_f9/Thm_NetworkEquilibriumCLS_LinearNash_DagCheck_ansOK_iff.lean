-- Prove2me | Theorems.hex_56.hex_f9.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_ansOK_iff
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.ansOK_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T01:49:32.077608+00:00
-- url     : https://prove2.me/theorems/56f95e9d-30fc-5e95-a359-a3201701edf3
-- title:
--   The answer test decides exact Nash equilibrium
-- statement:
--   Let $G$ be a valid acyclic linear network congestion game and let $a$ assign to each player $i$ a finite list of entries $(P,p)$ (an edge-index list and a rational weight). The answer test of the checker accepts $a$ if and only if $a$ is a valid sparse answer, that is,
--
--   1. every edge list $P$ in $a_i$ is a simple $s_i$–$t_i$ path and every $p\ge0$,
--   2. the weights of each player sum to $1$, and
--   3. the induced mixed profile $\sigma$ (grouping entries by edge set) is an exact mixed Nash equilibrium (Definition 2.6): no player can lower her expected cost by deviating to a pure path.
--
--   The answer test compares, in integer arithmetic after scaling by the products of all denominators, the expected cost of player $i$ with the shortest $s_i$–$t_i$ distance (Bellman–Ford) for the edge weights
--   $$w_i(e)=\alpha_e\Big(1+\sum_{j\ne i}\mu_j(e)\Big),$$
--   where $\mu_j(e)$ is the probability that player $j$ uses edge $e$.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem ansOK_iff (G : Network) (hG : NetworkValid G) (hD : NetworkDAG G)
    (a : SparseAnswer G) :
    ansOK (dataOf G) (List.ofFn a) = true ↔ SparseAnswerValid G a := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
