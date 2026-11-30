-- Prove2me | Theorems.hex_c6.hex_29.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_pathOK_iff
-- name    : NetworkEquilibriumCLS.LinearNash.DagCheck.pathOK_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:01:18.457904+00:00
-- url     : https://prove2.me/theorems/c629c629-eb45-524f-988a-e96fcb5da227
-- title:
--   The path test decides simple paths
-- statement:
--   For a network game $G$, a player $i$ and a list $P$ of natural numbers, the path test accepts $P$ if and only if $P$ is the list of indices of a simple directed $s_i$–$t_i$ path of $G$ (edge indices in range, consecutive edges matching, all visited vertices distinct, ending at $t_i$; the empty list is accepted exactly when $s_i=t_i$).
--
--   Here $\mathrm{dataOf}(G)$ is the list-level data $(V,(t_e,h_e,\alpha_e)_{e},(s_i,t_i)_i)$ of a network game $G$, and the checker functions are those of the definition `NetworkEquilibriumCLS_LinearNash_DagCheck`.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 2.3 (Definition 2.6) and Theorem 5.1 (p.15): solutions of Network-Congestion-Nash on acyclic linear networks are verifiable in polynomial time

import Definitions.hex_f3.hex_71.Def_NetworkEquilibriumCLS_LinearNash_DagCheck

namespace NetworkEquilibriumCLS.LinearNash.DagCheck
theorem pathOK_iff (G : Network) (i : Fin G.players) (es : List ℕ) :
    pathOK (dataOf G) i.val es = true ↔ PathListValid G i es := by sorry
end NetworkEquilibriumCLS.LinearNash.DagCheck
