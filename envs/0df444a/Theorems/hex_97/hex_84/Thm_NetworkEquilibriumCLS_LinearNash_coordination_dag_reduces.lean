-- Prove2me | Theorems.hex_97.hex_84.Thm_NetworkEquilibriumCLS_LinearNash_coordination_dag_reduces
-- name    : NetworkEquilibriumCLS.LinearNash.coordination_dag_reduces
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:01:58.093471+00:00
-- url     : https://prove2.me/theorems/97845695-6e2c-4a6a-9fe0-bdcd8e1855bd
-- title:
--   Network-Coordination-Nash reduces to acyclic linear Network-Congestion-Nash
-- statement:
--   Network-Coordination-Nash reduces in polynomial time to exact Nash equilibrium search in linear network congestion games on directed acyclic graphs without parallel edges:
--
--   $$\textsc{Network-Coordination-Nash}\ \le_p\ S_{\mathrm{DAG}}.$$
--
--   Given a binary-action network coordination game $G$ with $N$ players and rational common-payoff matrices $A^{ij}\in[0,1]^{2\times2}$, the instance map builds the grid network of Section 5 (adapted from Ackermann, Röglin and Vöcking): one entrance row and one exit column per action label $r(i,a)=2i-1+a$, a shared congestion edge of coefficient $w_{r r'}=1-A^{ij}_{ab}$ at every position of two different players, row edges of cost $rD$, source and destination edges with the latencies of Eq. (10), and auxiliary players that make all latencies linear. In every exact Nash equilibrium of the constructed game, each original player uses only its two canonical paths, and setting $x_i$ to the probability of the canonical path of label $2i$ yields an exact Nash equilibrium of $G$. The decoder computes this $x$ and is correct for every exact equilibrium, of any encoding length.
--
--   **Formalization Note** Answers of the congestion problem are finite lists of simple paths (edge-index lists) with rational probabilities, and every simple path counts as a deviation. Both maps run in polynomial time on Cook's one-tape machines.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Theorem 5.1 (p.14), proof on pp.14-16 (construction of Figure 2, Eqs. (10), (11))

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem coordination_dag_reduces : SearchReduces coordinationSearch dagSearch := by sorry

end NetworkEquilibriumCLS.LinearNash
