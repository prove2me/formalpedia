-- Prove2me | Theorems.hex_a4.hex_5c.Thm_TransvCZAlmostGood_proposition_3_4
-- name    : TransvCZAlmostGood.proposition_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:47.449652+00:00
-- url     : https://prove2.me/theorems/a45c9268-4fda-5de8-a0a7-ff46c31f1346
-- title:
--   Proposition 3.4 — Leibniz rule for the sheaved simplicial cap product
-- statement:
--   Let $X$ be a finite simplicial complex with ordered vertices and $\mathcal F,\mathcal G$ sheaves on it over $\mathbb F_q$, $q$ a power of $2$, and $\frown$ the cap product of Definition 3.3. For $\alpha\in C^p(X,\mathcal F)$ and $x\in C_{p+q+1}(X,\mathcal F\otimes\mathcal G)$,
--   1. $\alpha\frown x\in C_{q+1}(X,\mathcal G)$, and
--   2. $$\partial(\alpha\frown x)=(\delta\alpha)\frown x+\alpha\frown(\partial x).$$
--
--   This is the chain-level compatibility that makes the cap product descend to (co)homology.
--
--   Differences from the source:
--   - reading: simplicial complex X (vertices ordered as [v_0,…,v_k]) → simplicial complex whose vertex set is partially ordered with every simplex a chain; reason: the front/back faces need a vertex order; this covers a total vertex order and the barycentric subdivisions used later
--   - encoding: C^p(X,F), C_p(X,F) as separate spaces → one space of all-degree (co)chains with the predicates IsDeg / IsChainDeg; products are indexed by the degrees; reason: same objects; a product is zero off its target degree
--   - encoding: chains identified with cochains through a basis, F^T a transposed matrix → chains are dual vectors and F^T is the dual map; reason: basis-free form of the same identification (p. 6)
-- source:
--   Li, Li, Liu, arXiv:2604.01874v2, Proposition 3.4, eqs. (3.10)–(3.14), p. 10

import Mathlib
import Definitions.hex_0d.hex_86.Def_TransvCZAlmostGood_Simplicial

namespace TransvCZAlmostGood

open Classical in
/-- Proposition 3.4 (Leibniz rule for the simplicial cap product): for `α ∈ C^p(X, F)` and
`x ∈ C_{p+q+1}(X, F ⊗ G)`, `α ⌢ x ∈ C_{q+1}(X, G)` and `∂(α ⌢ x) = (δα) ⌢ x + α ⌢ (∂x)`. -/
theorem proposition_3_4 {V : Type} [PartialOrder V] [Fintype V] {K : Type} [Field K] [Fintype K]
    [CharP K 2] (L : OSC V) (F G : PSheaf K L.Simp) (p q : ℕ) (α : Cochain F)
    (x : Chain (F.tensor G)) (hα : IsDeg p α) (hx : IsChainDeg (p + q + 1) x) :
    IsChainDeg (q + 1) (simpCap L p (q + 1) F G α x) ∧
      boundary G (simpCap L p (q + 1) F G α x) =
        simpCap L (p + 1) q F G (coboundary F α) x +
          simpCap L p q F G α (boundary (F.tensor G) x) := by sorry

end TransvCZAlmostGood
