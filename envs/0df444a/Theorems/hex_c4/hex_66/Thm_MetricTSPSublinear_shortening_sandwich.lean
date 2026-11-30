-- Prove2me | Theorems.hex_c4.hex_66.Thm_MetricTSPSublinear_shortening_sandwich
-- name    : MetricTSPSublinear.shortening_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:09:52.417362+00:00
-- url     : https://prove2.me/theorems/c466e267-dd14-4925-8602-4e15864dfa84
-- title:
--   $d_{T^*}(u,v)\le d(u,v)\le d_T(u,v)$ and $d_T-d\le M-w(T^*)$
-- statement:
--   The distance sandwich from the overview of Azarmehr–Behnezhad (Section 2.1.2): "for any vertices $u$ and $v$, the tree distances sandwich the metric distance: $d_{T^*}(u,v)\le d(u,v)\le d_T(u,v)$, where the first inequality follows from the fact that $T^*$ is dominated by the metric, and the second inequality follows from the metric property (i.e., the triangle inequality). Therefore, $w(T^*)\approx M$ means that $d(u,v)$ is the same as $d_T(u,v)$ up to a small perturbation."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$.
--   2. $T$ (edge set $E$) is a spanning tree of the complete graph, with weights $w_T(\{a,b\})=d(a,b)$ and weight $w(T)=\sum_{e\in E}w_T(e)$. In the paper, $T$ is an MST and $w(T)=M$.
--   3. $T'$ is a dominated shortening of $T$: weights $0\le w_{T'}(e)\le w_T(e)$ on $E$, with $d_{T'}(u,v)\le d(u,v)$ for all $u,v$.
--   4. $d_T$ and $d_{T'}$ are the path distances in $T$ with weights $w_T$ and $w_{T'}$.
--
--   **Claim.** For all $u,v\in V$:
--
--   1. $d_{T'}(u,v)\le d(u,v)\le d_T(u,v)$;
--   2. (quantitative perturbation) $\;0\le d_T(u,v)-d(u,v)\le w(T)-w(T')$.
--
--   Item 2 makes the remark quantitative. If $w(T')\ge M-\eta$, then every metric distance agrees with the MST path distance up to an additive $\eta$.
--
--   **Formalization Note** `treeDist E f u v` sums $f$ over the edges of $E$ separating $u$ from $v$, which in a tree are the edges of the $u$–$v$ path. `IsSpanningTree` is the `CombOpt` notion (connected and circuit-free).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.2, distance sandwich (p.3)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_82.hex_40.Def_DoublingMST_treeWeight
import Definitions.hex_04.hex_18.Def_DoublingMST_completeGraph
import Definitions.hex_98.hex_d3.Def_CombOpt_SpanningTree_Graph_IsSpanningTree
import Definitions.hex_64.hex_e0.Def_MetricTSPSublinear_IsDominatedShortening

namespace MetricTSPSublinear

theorem shortening_sandwich {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (hE : (DoublingMST.completeGraph n).IsSpanningTree E)
    (w' : Sym2 (Fin n) → ℝ) (hw' : IsDominatedShortening d E w') (u v : Fin n) :
    treeDist E w' u v ≤ d u v ∧ d u v ≤ treeDist E (DoublingMST.edgeCost d) u v ∧
      treeDist E (DoublingMST.edgeCost d) u v - d u v ≤ DoublingMST.treeWeight d E - ∑ e ∈ E, w' e := by
  sorry

end MetricTSPSublinear
