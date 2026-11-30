-- Prove2me | Theorems.hex_98.hex_48.Thm_NetworkEquilibriumCLS_LinearNash_FKLMPS_node_bias
-- name    : NetworkEquilibriumCLS.LinearNash.FKLMPS.node_bias
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:59:02.975591+00:00
-- url     : https://prove2.me/theorems/9848514a-78b4-5c8c-aaf5-71b047eb0a90
-- title:
--   Node-Max-Cut: a vertex lies on the side its neighbours outweigh
-- statement:
--   Let $G$ be a vertex-weighted graph in which the edge $\{u,v\}$ weighs $w_uw_v$, and let $b$ be a local max-cut of $G$. Let $q$ be a vertex of positive weight whose neighbours are exactly the (distinct) vertices of a list $L$. For a side $c$, if the neighbours of $q$ on side $c$ weigh strictly less than the neighbours on side $\neg c$,
--
--   $$\sum_{r\in L,\ b(r)=c} w_r\;<\;\sum_{r\in L,\ b(r)=\neg c} w_r,$$
--
--   then $b(q)=c$.
--
--   In the language of FKLMPS, a neighbour $r$ exerts on $q$ a bias of $w_r$ towards the side opposite to $r$; the lemma says that at a local optimum $q$ follows its strictly larger total bias. Unlike a pure dominance statement it allows neighbours to *cancel* (two equal-weight neighbours on opposite sides contribute nothing), which is how the proofs of Lemmas 3, 5, 6 and 11-13 of Appendix C argue.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node Max-Cut and Computing Equilibria in Linear Weighted Congestion Games, arXiv:1911.08704v2 (https://arxiv.org/abs/1911.08704), Appendix C, the 'bias' arguments in the proofs of Lemmas 3-16 (Appendix C.3-C.6).

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
open Finset NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.FKLMPS.node_bias (G : NodeGraph) (b : Fin G.n → Bool) (hb : LocalMaxCut G.edgeW b)
    (q : Fin G.n) (L : List (Fin G.n)) (hL : L.Nodup)
    (hN : ∀ r, symW G.edgeW q r = if r ∈ L then G.wt q * G.wt r else 0) (hq : 0 < G.wt q)
    (c : Bool)
    (hdom : ((L.filter (fun r => b r = c)).map G.wt).sum <
      ((L.filter (fun r => b r = !c)).map G.wt).sum) : b q = c := by sorry
