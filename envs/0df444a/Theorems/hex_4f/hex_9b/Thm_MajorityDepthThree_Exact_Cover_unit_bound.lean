-- Prove2me | Theorems.hex_4f.hex_9b.Thm_MajorityDepthThree_Exact_Cover_unit_bound
-- name    : MajorityDepthThree.Exact.Cover.unit_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:17:41.101651+00:00
-- url     : https://prove2.me/theorems/4f9bcc55-f623-5b76-a4ec-c0934f8f23dc
-- title:
--   Unit clauses halve the normalised covering cost (Lemma 5.14)
-- statement:
--   Let $G$ be a valid monotone CNF on $V$ and let $U\subseteq V$ be a set of variables each of which forms a unit clause $(x)$ of $G$. Let $G'$ consist of the clauses of $G$ disjoint from $U$, viewed on the ground set $V\setminus U$. If $C_{\mathcal T(G')}\le\omega\,p^{|V\setminus U|}$, then
--
--   $$C_{\mathcal T(G)}\le2^{-|U|}\,\omega\,p^{|V|}.$$
--
--   This is the unit-clause reduction of Lemma 5.14, applied to several unit clauses at once.
-- source:
--   Gurumukhani, Kleber, Paturi, Rosin, Saks, Talebanfard, The Exact Complexity of Majority in Depth-Three Circuits with Bottom Fan-in Three, STOC 2027 submission #677 (Oct 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/677.pdf, p.15, Lemma 5.14

import Definitions.hex_1b.hex_7b.Def_MajorityDepthThree_Exact_CoverInduction

set_option autoImplicit false

namespace MajorityDepthThree.Exact.Cover

theorem unit_bound {α : Type} [DecidableEq α] (V U : Finset α) (G : CNF α)
    (hv : ValidCNF V G) (hm : Monotone G)
    (hU : ∀ x ∈ U, (({x} : Finset α), (∅ : Finset α)) ∈ G) (ω : ℝ)
    (hb : coverValue (transversals (V \ U) (G.filter (fun c => Disjoint c.1 U))) r q ≤
      ω * p ^ (V \ U).card) :
    coverValue (transversals V G) r q ≤ (1 / 2 : ℝ) ^ U.card * ω * p ^ V.card := by sorry

end MajorityDepthThree.Exact.Cover
