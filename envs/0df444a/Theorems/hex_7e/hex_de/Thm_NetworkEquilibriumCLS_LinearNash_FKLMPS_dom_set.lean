-- Prove2me | Theorems.hex_7e.hex_de.Thm_NetworkEquilibriumCLS_LinearNash_FKLMPS_dom_set
-- name    : NetworkEquilibriumCLS.LinearNash.FKLMPS.dom_set
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:53:53.936964+00:00
-- url     : https://prove2.me/theorems/7ede868f-3dd1-5f0a-9cb9-8e603861982f
-- title:
--   Local max-cut: a vertex dominated by a one-sided set lies on the other side
-- statement:
--   Let $w$ be a nonnegative integer edge-weight function on the vertex set $\{0,\dots,n-1\}$ (stored in its upper triangle, with symmetric weight $\bar w(q,r)$), and let $b$ be a **local max-cut**, i.e. a cut that no single-vertex flip improves. Let $q$ be a vertex and $S$ a set of vertices that all lie on the same side $d$ of the cut. If the edges from $q$ into $S$ outweigh all other edges at $q$,
--
--   $$\sum_{r\notin S}\bar w(q,r)\;<\;\sum_{r\in S}\bar w(q,r),$$
--
--   then $q$ lies on the opposite side: $b(q)=\neg d$.
--
--   This is the basic *dominance* argument used for every gadget in the reduction from Circuit-Flip to Node-Max-Cut of FKLMPS (Appendix C): a vertex whose heavy neighbours are already fixed on one side is forced to the other side at every local optimum.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node Max-Cut and Computing Equilibria in Linear Weighted Congestion Games, arXiv:1911.08704v2 (https://arxiv.org/abs/1911.08704), Appendix C, dominance argument used throughout Appendix C (e.g. proofs of Lemmas 10-15).

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
import Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
open Finset NetworkEquilibriumCLS.LinearNash

theorem NetworkEquilibriumCLS.LinearNash.FKLMPS.dom_set {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : LocalMaxCut w b) (q : Fin n) (S : Finset (Fin n)) (d : Bool)
    (hS : ∀ r ∈ S, b r = d)
    (hdom : ∑ r ∈ Sᶜ, symW w q r < ∑ r ∈ S, symW w q r) : b q = !d := by sorry
