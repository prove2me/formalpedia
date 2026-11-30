-- Prove2me | Theorems.hex_b5.hex_8d.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_bf_spec
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.bf_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:07:22.755707+00:00
-- url     : https://prove2.me/theorems/b58dd251-6f03-4c0f-9860-b87f7e63ec79
-- title:
--   Bellman–Ford computes shortest path distances in an acyclic network
-- statement:
--   Let $G$ be an acyclic network game, $w:\mathbb N\to\mathbb N$ edge weights, $M\in\mathbb N$ a cap and $i$ a player. Let $D$ be the value at $t_i$ after $V$ rounds of Bellman–Ford from $s_i$, started with $0$ at $s_i$ and $M$ elsewhere. Then
--
--   1. $D\le\sum_{e\in P}w(e)$ for every simple $s_i$–$t_i$ path $P$, and
--   2. if $D<M$, there is a simple $s_i$–$t_i$ path $P$ with $\sum_{e\in P}w(e)\le D$.
--
--   In particular, if some path has weight $<M$, then $D$ is exactly the shortest path distance.
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem bf_spec (G : Network) (hD : NetworkDAG G) (w : ℕ → ℕ) (M dflt : ℕ)
    (i : Fin G.players) :
    (∀ es : List (Fin G.edges), IsPath G i es →
      (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt ≤
        (es.map fun e => w e.val).sum) ∧
    ((bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt < M →
      ∃ es : List (Fin G.edges), IsPath G i es ∧
        (es.map fun e => w e.val).sum ≤ (bf (dataOf G) w (G.source i).val M).getD (G.sink i).val dflt) := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
