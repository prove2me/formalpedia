-- Prove2me | Theorems.hex_5b.hex_ee.Thm_NetworkEquilibriumCLS_LinearNash_dag_cls_hard
-- name    : NetworkEquilibriumCLS.LinearNash.dag_cls_hard
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T22:43:38.771639+00:00
-- url     : https://prove2.me/theorems/5beef005-2078-5882-a2ff-e8422a4e7fc5
-- title:
--   Exact linear network congestion Nash on DAGs is CLS-hard
-- statement:
--   Let $S_{\mathrm{DAG}}$ be the search problem: given an explicitly encoded linear network congestion game on a directed acyclic graph without parallel edges (nonnegative rational coefficients $\alpha_e$, latency $\ell_e(k)=\alpha_e k$, every player having a feasible source–sink path), find an exact mixed Nash equilibrium given as a finite list of simple paths with rational probabilities for each player, where every simple path is an admissible deviation. Then
--
--   $$S_{\mathrm{DAG}}\ \text{is CLS-hard},$$
--
--   i.e. every problem in CLS (a TFNP problem that reduces to the canonical 3D-Continuous-Localopt problem) admits a polynomial-time search reduction to $S_{\mathrm{DAG}}$ whose decoder is correct for every exact equilibrium of the constructed game, of any encoding length.
--
--   This is the hardness half of Theorem 5.1. It is obtained from the CLS-hardness of exact Quadratic-KKT (Fearnley–Goldberg–Hollender–Savani 2025), Theorem 4.5 (Quadratic-KKT $\le_p$ Bilinear-KKT), Lemma 2.5 (Bilinear-KKT $\le_p$ network coordination) and the network construction of Section 5.
--
--   **Formalization Note** The answer relation is not length-bounded; the hardness for every length-bounded variant `bounded dagSearch k` follows immediately, since bounding answers only removes answers.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Theorem 5.1 (p.14) hardness part, Section 5 proof (pp.14-16)

import Mathlib
import Definitions.hex_98.hex_93.Def_NetworkEquilibriumCLS_LinearNash_Complexity

namespace NetworkEquilibriumCLS.LinearNash

theorem dag_cls_hard : CLSHard dagSearch := by sorry

end NetworkEquilibriumCLS.LinearNash
