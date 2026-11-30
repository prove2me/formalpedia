-- Prove2me | Theorems.hex_bb.hex_a7.Thm_MajorityDepthThree_Exact_Cover_iso_bound
-- name    : MajorityDepthThree.Exact.Cover.iso_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:18:40.185468+00:00
-- url     : https://prove2.me/theorems/bba76c8c-47ef-4c81-8a2c-4a0ca7b0c847
-- title:
--   Isolated variables multiply the normalised covering cost by $\beta$
-- statement:
--   Let $G$ be a valid monotone CNF on $V$ and let $I\subseteq V$ be a set of variables occurring in no clause of $G$. If $C_{\mathcal T_{V\setminus I}(G)}\le\omega\,p^{|V\setminus I|}$ with $\omega\ge0$, then
--
--   $$C_{\mathcal T_V(G)}\le\beta^{|I|}\,\omega\,p^{|V|},\qquad\beta=\frac{1+q}{2}.$$
--
--   This is the isolated-variable reduction of Section 5.4: each isolated variable contributes a factor $p\beta=r+\tfrac12$ to the covering cost.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.15, Section 5.4

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem iso_bound {α : Type} [DecidableEq α] (V I : Finset α) (G : CNF α)
    (hv : ValidCNF V G) (hm : Monotone G) (hI : I ⊆ V) (hiso : ∀ c ∈ G, Disjoint c.1 I)
    (ω : ℝ) (hω : 0 ≤ ω)
    (hb : coverValue (transversals (V \ I) G) r q ≤ ω * p ^ (V \ I).card) :
    coverValue (transversals V G) r q ≤ isoFactor ^ I.card * ω * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
