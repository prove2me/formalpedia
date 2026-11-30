-- Prove2me | Theorems.hex_50.hex_ac.Thm_MetricTSPSublinear_mst_path_bottleneck
-- name    : MetricTSPSublinear.mst_path_bottleneck
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:31:48.68381+00:00
-- url     : https://prove2.me/theorems/50acc754-d27e-5a15-9eee-3a69f099be2f
-- title:
--   Claim 9.12: tree paths in a maximum spanning tree are bottleneck paths
-- statement:
--   The maximum-spanning-tree property used in the proof of **Claim 9.12** of Azarmehr–Behnezhad: "Let $R$ denote the maximum spanning tree. For $u,v\neq z$, every edge on their path in $R$ has weight at least $g_{uv}$, since $R$ has maximum length. Their components therefore merge at depth at least $g_{uv}$."
--
--   **Setting.**
--
--   1. The vertex set is $\{0,\dots,m\}$, and $g$ is an arbitrary real weight on unordered pairs, here the Gromov products (18).
--   2. $R$ is a spanning tree of the complete graph on these vertices. It has maximum total weight: $\sum_{e\in T}g(e)\le\sum_{e\in R}g(e)$ for every spanning tree $T$.
--
--   **Claim** (bottleneck paths). For every two vertices $a,b$ there is a walk in $R$ from $a$ to $b$ all of whose edges $e$ satisfy
--   $$g(e)\ge g(a,b).$$
--
--   In a tree the walk can be shortened to the unique $a$–$b$ path, so this is the paper's statement that every edge on the $R$-path between $a$ and $b$ has weight at least $g_{ab}$. In the merge-tree construction it means that $a$ and $b$ are joined at depth at least $g_{ab}$, which gives $d_C(a,b)\le h_a+h_b-2g_{ab}=\rho(a,b)$. This is the cycle property of maximum spanning trees, stated for arbitrary real weights.
--
--   **Formalization Note** Spanning trees are `SimpleGraph`s satisfying `IsTree`, and the edges of a walk are `Walk.edges`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.4, proof of Claim 9.12, second paragraph (p.44)

import Mathlib

namespace MetricTSPSublinear

open scoped Classical in
theorem mst_path_bottleneck {m : ℕ} (g : Sym2 (Fin (m + 1)) → ℝ) (R : SimpleGraph (Fin (m + 1)))
    (hR : R.IsTree)
    (hmax : ∀ T : SimpleGraph (Fin (m + 1)), T.IsTree → ∑ e ∈ T.edgeFinset, g e ≤ ∑ e ∈ R.edgeFinset, g e)
    (a b : Fin (m + 1)) : ∃ p : R.Walk a b, ∀ e ∈ p.edges, g s(a, b) ≤ g e := by sorry

end MetricTSPSublinear
