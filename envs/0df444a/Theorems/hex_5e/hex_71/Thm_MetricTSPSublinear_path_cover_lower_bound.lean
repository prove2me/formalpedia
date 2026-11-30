-- Prove2me | Theorems.hex_5e.hex_71.Thm_MetricTSPSublinear_path_cover_lower_bound
-- name    : MetricTSPSublinear.path_cover_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:21:17.207419+00:00
-- url     : https://prove2.me/theorems/5e7112c6-b7c8-5faa-97d2-e7d83c4a37eb
-- title:
--   Claim 8.6: if dominating pairs' tree paths cover a tree, their cost is at least its weight
-- statement:
--   The path-cover lower bound in the proof of **Claim 8.6** of Azarmehr–Behnezhad ($R_P-G_P\le m_P$): "We build a tree of weight $R_P-G_P$, and argue that any port-rooted spanning forest must have a larger weight. ... the tree distances are dominated by all the edge costs used to define the port-rooted MSF ... Now, consider the edges in the port-rooted MSF. For each edge, consider the corresponding path in the tree we constructed. Since the tree has all the ports contracted into one vertex, these paths cover the tree. Therefore, the port-rooted MSF has weight at least $R_P-G_P$."
--
--   **Setting.**
--
--   1. $E$ is a set of tree edges on $\{0,\dots,n-1\}$ with weights $w(e)\ge0$. For vertices $x,y$, $P(x,y)\subseteq E$ is the tree path (the edges separating $x$ from $y$), and $d_w(x,y)=\sum_{e\in P(x,y)}w(e)$.
--   2. $F$ is a finite set of pairs (the forest edges), with costs $c(f)$.
--   3. Domination: $d_w(x,y)\le c(x,y)$ for every $(x,y)\in F$.
--   4. Covering: every tree edge $e\in E$ lies on $P(x,y)$ for some $(x,y)\in F$.
--
--   **Claim.**
--   $$\sum_{e\in E}w(e)\;\le\;\sum_{f\in F}c(f).$$
--
--   In Claim 8.6 the tree is the contracted surviving hanging part of a cell, of weight $R_P-G_P$, and $F$ is a port-rooted MSF of weight $m_P$.
--
--   **Formalization Note** Paths are given by separating edges (`pathEdges`, `treeDist`). No tree hypothesis is needed for the inequality.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.1, proof of Claim 8.6 (p.27)

import Mathlib
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist

namespace MetricTSPSublinear

theorem path_cover_lower_bound {n : ℕ} (E : Finset (Sym2 (Fin n))) (w : Sym2 (Fin n) → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e) (F : Finset (Fin n × Fin n)) (c : Fin n × Fin n → ℝ)
    (hdom : ∀ f ∈ F, treeDist E w f.1 f.2 ≤ c f)
    (hcov : ∀ e ∈ E, ∃ f ∈ F, e ∈ pathEdges E f.1 f.2) :
    ∑ e ∈ E, w e ≤ ∑ f ∈ F, c f := by sorry

end MetricTSPSublinear
