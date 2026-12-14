-- Prove2me | Theorems.hex_7b.hex_42.Thm_TransvCZAlmostGood_proposition_3_2
-- name    : TransvCZAlmostGood.proposition_3_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:32:00.490205+00:00
-- url     : https://prove2.me/theorems/7b421c24-dc45-5d0b-9f21-c03920ce169b
-- title:
--   Proposition 3.2 — Leibniz rule for the sheaved simplicial cup product
-- statement:
--   Let $X$ be a finite simplicial complex with ordered vertices, $\mathcal F,\mathcal G$ sheaves on it over a finite field $\mathbb F_q$ of characteristic $2$, and $\smile$ the cup product of Definition 3.1. For $\alpha\in C^p(X,\mathcal F)$ and $\beta\in C^q(X,\mathcal G)$,
--   $$\delta(\alpha\smile\beta)=(\delta\alpha)\smile\beta+\alpha\smile(\delta\beta).$$
--
--   The Leibniz rule makes the cup product well defined on cohomology; it is the basis of the invariance of the forms $I_\xi$.
--
--   Differences from the source:
--   - reading: simplicial complex X (vertices ordered as [v_0,…,v_k]) → simplicial complex whose vertex set is partially ordered with every simplex a chain; reason: the front/back faces need a vertex order; this covers a total vertex order and the barycentric subdivisions used later
--   - encoding: C^p(X,F), C_p(X,F) as separate spaces → one space of all-degree (co)chains with the predicates IsDeg / IsChainDeg; products are indexed by the degrees; reason: same objects; a product is zero off its target degree
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 3.2, eq. (3.3), p. 9 (attributed to [9], Proposition 4.3, reproved there)

import Mathlib
import Definitions.hex_0d.hex_86.Def_TransvCZAlmostGood_Simplicial

namespace TransvCZAlmostGood

open Classical in
/-- Proposition 3.2 (Leibniz rule for the simplicial cup product, eq. (3.3)). -/
theorem proposition_3_2 {V : Type} [PartialOrder V] [Fintype V] {K : Type} [Field K] [Fintype K]
    [CharP K 2] (L : OSC V) (F G : PSheaf K L.Simp) (p q : ℕ) (α : Cochain F) (β : Cochain G)
    (hα : IsDeg p α) (hβ : IsDeg q β) :
    coboundary (F.tensor G) (simpCup L p q F G α β) =
      simpCup L (p + 1) q F G (coboundary F α) β + simpCup L p (q + 1) F G α (coboundary G β) := by sorry

end TransvCZAlmostGood
