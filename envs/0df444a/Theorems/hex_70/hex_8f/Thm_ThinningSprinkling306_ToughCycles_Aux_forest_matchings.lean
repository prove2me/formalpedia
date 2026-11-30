-- Prove2me | Theorems.hex_70.hex_8f.Thm_ThinningSprinkling306_ToughCycles_Aux_forest_matchings
-- name    : ThinningSprinkling306.ToughCycles.Aux.forest_matchings
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:47:43.701715+00:00
-- url     : https://prove2.me/theorems/708fea7b-c636-5d5b-ad79-ba7eab98d7d9
-- title:
--   Component-minimal linear forest with matchable endpoints
-- statement:
--   Let $G$ be a graph on $\{0,\dots,n-1\}$ and let $V_0,V_1,\dots,V_k$ be pairwise disjoint vertex sets. Suppose that for every $i\ge1$ and every independent set $I\subseteq V_0$ of $G$,
--
--   $$|N_G(I)\cap V_i|\ \ge\ 2|I|.$$
--
--   Then there is a spanning linear forest $F$ of $V_0$ (vertex-disjoint simple paths of $G$, singletons allowed, whose vertex sets partition $V_0$) such that, for every $i\ge1$, $G$ contains a matching from the set of endpoints of $F$ into $V_i$ covering all endpoints.
--
--   This is the deterministic step of the proof of Theorem 1.6: a spanning linear forest with the minimum number of paths has no edges between endpoints of distinct paths, so every set of endpoints contains an independent set of half its size, and Hall's condition follows.
--
--   **Formalization Note** The forest is a `LinearForest G (V 0)`; the matching is `MatchingInto G F.endpoints (V i)`, an injective adjacency-respecting map.
-- source:
--   Christoph, Hunter, Sudakov, Thinning and Sprinkling (STOC 2027 #306), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/306.pdf, Section 5.1, proof of Theorem 1.6, printed p. 12 (last paragraph)

import Definitions.hex_46.hex_26.Def_ThinningSprinkling306_ToughCycles_Paths

namespace ThinningSprinkling306.ToughCycles.Aux

open Classical in
/-- Proof of Theorem 1.6 (printed p. 12): a component-minimal spanning linear forest of G[V₀]
has endpoints matchable into every reservoir satisfying the Hall-type expansion condition. -/
theorem forest_matchings {n k : ℕ} (G : SimpleGraph (Fin n))
    (V : Fin (k + 1) → Finset (Fin n))
    (hV : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (hhall : ∀ i : Fin (k + 1), i ≠ 0 → ∀ I : Finset (Fin n), I ⊆ V 0 →
      (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) →
      2 * I.card ≤ ((V i).filter fun w => ∃ u ∈ I, G.Adj u w).card) :
    ∃ F : LinearForest G (V 0), ∀ i : Fin (k + 1), i ≠ 0 → MatchingInto G F.endpoints (V i) := by
  sorry

end ThinningSprinkling306.ToughCycles.Aux
