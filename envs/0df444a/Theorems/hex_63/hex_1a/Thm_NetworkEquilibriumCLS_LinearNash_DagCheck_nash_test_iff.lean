-- Prove2me | Theorems.hex_63.hex_1a.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_nash_test_iff
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.nash_test_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:48:38.364006+00:00
-- url     : https://prove2.me/theorems/631a5929-3b5d-56fb-85fc-ff977fc70b6f
-- title:
--   The integer Nash test of the checker is exact
-- statement:
--   Let $G$ be a valid acyclic linear network congestion game and $a$ an answer whose entries are simple paths with nonnegative weights summing to $1$ for every player. With $\mu_j(e)$ and $w_i(e)=\alpha_e(1+\sum_{j\ne i}\mu_j(e))$ as in `sparse_nash_iff`, the integer test of the checker for player $i$,
--   $$\mathrm{expN}_i\le D_p\cdot\mathrm{bestN}_i,$$
--   holds if and only if
--   $$\sum_{(P,p)\in a_i}p\sum_{e\in P}w_i(e)\ \le\ \sum_{e\in Q}w_i(e)\quad\text{for every simple } s_i\text{–}t_i \text{ path } Q .$$
--
--   Here every rational is scaled to a natural number by the products $D_\alpha$ and $D_p$ of the denominators of the coefficients and of the probabilities, and $\mathrm{bestN}_i$ is the Bellman–Ford distance from $s_i$ to $t_i$ for the scaled weights, with cap one more than the total scaled weight.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem nash_test_iff (G : Network) (hG : NetworkValid G) (hD : NetworkDAG G)
    (a : SparseAnswer G)
    (ha : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1)
    (i : Fin G.players) :
    expN (dataOf G) (List.ofFn a) i.val ≤ dP (List.ofFn a) * bestN (dataOf G) (List.ofFn a) i.val ↔
      ∀ es : List (Fin G.edges), IsPath G i es →
        ((a i).map fun en => en.2 * (en.1.map fun e => eA (dataOf G) e *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e ∈ f.1 then f.2 else 0).sum)).sum).sum ≤
        (es.map fun e => eA (dataOf G) e.val *
            (1 + ∑ j ∈ Finset.univ.erase i, ((a j).map fun f => if e.val ∈ f.1 then f.2 else 0).sum)).sum := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
