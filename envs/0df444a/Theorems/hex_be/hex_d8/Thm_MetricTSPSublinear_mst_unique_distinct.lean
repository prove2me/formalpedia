-- Prove2me | Theorems.hex_be.hex_d8.Thm_MetricTSPSublinear_mst_unique_distinct
-- name    : MetricTSPSublinear.mst_unique_distinct
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:44:27.156504+00:00
-- url     : https://prove2.me/theorems/bed8cfe5-8330-5103-bddc-c12138adcab5
-- title:
--   Sec 3: with distinct (tie-broken) edge weights the MST $T$ is unique
-- statement:
--   Uniqueness of the minimum spanning tree under distinct edge weights, the convention fixed in **Section 3 (Preliminaries)** of Azarmehr–Behnezhad: "We use … $T$ to denote the minimum spanning tree … We also assume distinct edge weights by tie-breaking through edge IDs."
--
--   **Setting.**
--
--   1. The vertex set is $V=\{0,\dots,m\}$, and $w$ assigns a real weight to every unordered pair.
--   2. The weights of non-loop pairs are pairwise distinct: for pairs $e,f$ with distinct endpoints, $w(e)=w(f)$ implies $e=f$.
--   3. $T_1$ and $T_2$ are spanning trees of $V$ that are both of minimum total weight: $\sum_{e\in T_i}w(e)\le\sum_{e\in T}w(e)$ for every spanning tree $T$.
--
--   **Claim.**
--   $$T_1=T_2 .$$
--
--   So with tie-broken weights "the minimum spanning tree $T$" is well defined. Every algorithm in the paper (Kruskal, Prim, the rooted MSF) produces the same tree, and statements about $T$ do not depend on which minimum tree is chosen.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 3 (Preliminaries), 'T to denote the minimum spanning tree' and 'We also assume distinct edge weights by tie-breaking through edge IDs' (pp.9-10)

import Mathlib

namespace MetricTSPSublinear

open scoped Classical in
theorem mst_unique_distinct {m : ℕ} (w : Sym2 (Fin (m + 1)) → ℝ)
    (hw : ∀ e f : Sym2 (Fin (m + 1)), ¬ e.IsDiag → ¬ f.IsDiag → w e = w f → e = f)
    (T₁ T₂ : SimpleGraph (Fin (m + 1))) (h₁ : T₁.IsTree) (h₂ : T₂.IsTree)
    (hmin₁ : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      ∑ e ∈ T₁.edgeFinset, w e ≤ ∑ e ∈ T.edgeFinset, w e)
    (hmin₂ : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree →
      ∑ e ∈ T₂.edgeFinset, w e ≤ ∑ e ∈ T.edgeFinset, w e) :
    T₁ = T₂ := by sorry

end MetricTSPSublinear
