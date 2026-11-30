-- Prove2me | Theorems.hex_c6.hex_27.Thm_NetworkEquilibriumCLS_LinearNash_network_to_localopt
-- name    : NetworkEquilibriumCLS.LinearNash.network_to_localopt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:16.428377+00:00
-- url     : https://prove2.me/theorems/c627ba36-9298-4b96-841c-834628e8bb75
-- title:
--   Network-Congestion-Nash lies in PLS
-- statement:
--   **PLS membership of equilibria in linear network congestion games.** There is an exponent $k$ such that the $k$-bounded Network-Congestion-Nash problem reduces in polynomial time to Localopt.
--
--   Given a network congestion game with homogeneous linear latencies $\ell_e(k)=\alpha_e k$, one builds in polynomial time Boolean circuits for a potential $V$ and a successor map $S$ on bit strings. Every $v$ with $V(S(v))\ge V(v)$ decodes in polynomial time to an exact Nash equilibrium of length at most $(n+1)^k+k$. The potential is Rosenthal's
--
--   $$\Phi(P_1,\dots,P_N)=\sum_e\sum_{j=1}^{x_e}\ell_e(j),$$
--
--   where $x_e$ is the number of players using $e$. It is scaled to integers, and the successor performs a best-response improvement computed by shortest paths. A local optimum of $\Phi$ is a pure Nash equilibrium, and a pure equilibrium is in particular an exact mixed equilibrium.
--
--   This is the PLS half of the CLS membership stated in the source after Theorem 5.1, following the treatment of congestion games in Daskalakis–Papadimitriou §3.
--
--   **Formalization Note** Localopt is the platform definition `ConstrSOSP.LocalOpt`.
-- source:
--   Ioannis Anagnostides, Ioannis Panageas, Jingming Yan, STOC 2027 submission #653 (October 2026), p.14 (PDF 15), membership paragraph following Theorem 5.1; Daskalakis, Papadimitriou, Continuous Local Search, SODA 2011, §3, Theorem 3.1 (congestion clause); Rosenthal 1973, Theorem 1

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity
import Definitions.hex_11.hex_b0.Def_ConstrSOSP_LocalOpt

namespace NetworkEquilibriumCLS.LinearNash

theorem network_to_localopt : ∃ k : ℕ, SearchReduces (bounded networkSearch k) ConstrSOSP.LocalOpt := by sorry

end NetworkEquilibriumCLS.LinearNash
