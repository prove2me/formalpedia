-- Prove2me | Theorems.hex_c7.hex_5f.Thm_MetricTSPSublinear_cut_feasible_total
-- name    : MetricTSPSublinear.cut_feasible_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:40:50.187128+00:00
-- url     : https://prove2.me/theorems/c75fcc88-d24a-5b45-b429-69c1e5db5fbf
-- title:
--   Sec 2.1.1: Cut-LP feasible points have total value $\ge |S|/2$
-- statement:
--   A quantitative form of the remark in **Section 2.1.1 (The Cut LP)** of Azarmehr–Behnezhad: "Intuitively, the constraints of the LP ensure that the chosen subgraph has the minimum weight among all subgraphs that fractionally span the entire vertex set. It has to be noted that the Cut LP is different from the typical LP relaxation for MST which also has the additional constraint that $\sum_ex_e=n-1$ and $\sum_{e\subseteq A}x_e\le|A|-1$."
--
--   **Setting.** $S$ is a finite vertex set with $|S|\ge2$. $x$ is a feasible point of the Cut LP on $S$: $x\ge0$ and $x(\delta_S(A))\ge1$ for every $\emptyset\ne A\subsetneq S$.
--
--   **Claim.**
--   $$\sum_{\{u,v\}\subseteq S,\ u\ne v}x_{uv}\ \ge\ \frac{|S|}2 .$$
--
--   So a fractionally spanning point carries total value at least $|S|/2$, attained by $x\equiv\frac12$ on a Hamiltonian cycle. In contrast, the MST relaxation forces exactly $|S|-1$. This is the gap between $K\approx M/2$ (cycle metric) and $K=M$ (path metric) in the overview's two examples.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 (The Cut LP), remarks after (P) on fractional spanning and the MST LP constraint sum x_e = n-1 (p.3)

import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cut_feasible_total {n : ℕ} (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (x : Sym2 (Fin n) → ℝ) (hx : IsCutFeasible S x) :
    (S.card : ℝ) / 2 ≤ ∑ e ∈ pairsIn S, x e := by sorry

end MetricTSPSublinear
