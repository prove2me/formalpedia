-- Prove2me | Theorems.hex_54.hex_c7.Thm_NetworkEquilibriumCLS_LinearNash_FKLMPS_node_dom
-- name    : NetworkEquilibriumCLS.LinearNash.FKLMPS.node_dom
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:20.214813+00:00
-- url     : https://prove2.me/theorems/54c72f21-42c1-4344-96dc-ef9237e8f8ba
-- title:
--   Node-Max-Cut dominance: vertex-weight form
-- statement:
--   Let $G$ be a vertex-weighted graph with weights $w_v$, where the edge $\{u,v\}$ weighs $w_u w_v$, and let $b$ be a local max-cut of $G$ (no single-vertex flip increases the cut). Let $q$ be a vertex of positive weight whose neighbourhood is exactly $N$ (so the symmetric weight between $q$ and $r$ is $w_q w_r$ for $r\in N$ and $0$ otherwise). Let $S\subseteq N$ be a set of neighbours all lying on side $d$. If
--
--   $$\sum_{r\in N\setminus S} w_r\;<\;\sum_{r\in S} w_r,$$
--
--   then $b(q)=\neg d$.
--
--   In Node-Max-Cut the *bias* that a neighbour $r$ exerts on $q$ is just its weight $w_r$; this lemma is the form of the dominance argument used in every gadget proof of FKLMPS Appendix C ("$q$ experiences bias at least … towards $\neg d$, which dominates").
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node Max-Cut and Computing Equilibria in Linear Weighted Congestion Games, arXiv:1911.08704v2 (https://arxiv.org/abs/1911.08704), Appendix C, dominance arguments in the proofs of Lemmas 10-16 (Appendix C).

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
open Finset NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.FKLMPS.node_dom (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (q : Fin G.n) (N S : Finset (Fin G.n)) (d : Bool)
    (hN : ∀ r, symW G.edgeW q r = if r ∈ N then G.wt q * G.wt r else 0)
    (hSN : S ⊆ N) (hS : ∀ r ∈ S, b r = d) (hq : 0 < G.wt q)
    (hdom : ∑ r ∈ N \ S, G.wt r < ∑ r ∈ S, G.wt r) : b q = !d := by sorry
