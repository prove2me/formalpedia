-- Prove2me | Theorems.hex_c9.hex_c1.Thm_MetricTSPSublinear_claim_3_2_sharp
-- name    : MetricTSPSublinear.claim_3_2_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:45:40.532552+00:00
-- url     : https://prove2.me/theorems/c9c155cc-ab05-54ee-83ef-4b171753e728
-- title:
--   Sharp Claim 3.2: $K\ge\frac{n}{2(n-1)}M$ (tight for the uniform metric)
-- statement:
--   A sharpened form of **Claim 3.2** of Azarmehr–Behnezhad, which states that the Cut LP value $K$ and the MST weight $M$ satisfy $M/2\le K\le M$. The lower bound improves by the factor $\frac{n}{n-1}$, and the improved bound is tight.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ with $n\ge2$. $M$ is the weight of a minimum spanning tree of the complete graph with edge weights $d$, and $K$ is the optimal value of the Cut LP (P) of Section 2.1.1 on $V$.
--
--   **Claim.**
--   $$n\,M\;\le\;2(n-1)\,K,\qquad\text{equivalently}\qquad K\;\ge\;\frac{n}{2(n-1)}\,M .$$
--
--   This is the classical fact that the undirected cut relaxation of the spanning tree problem has integrality gap $2(1-\frac1n)$. It is tight for the uniform metric $d\equiv1$, where $M=n-1$ and $K=n/2$ (platform theorem `MetricTSPSublinear.cutLP_star`). The paper only needs the weaker $M/2\le K$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.2 (M/2 ≤ K ≤ M), Section 3 (p.9); Cut LP (P) Section 2.1.1

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem claim_3_2_sharp {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) (hn : 2 ≤ n) :
    (n : ℝ) * DoublingMST.mstWeight d ≤ 2 * ((n : ℝ) - 1) * cutLP d Finset.univ := by sorry

end MetricTSPSublinear
