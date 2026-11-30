-- Prove2me | Theorems.hex_6a.hex_ae.Thm_MetricTSPSublinear_cutLP_pair_diam
-- name    : MetricTSPSublinear.cutLP_pair_diam
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:51.826873+00:00
-- url     : https://prove2.me/theorems/6aaedb52-9b9b-564e-8c8f-63073994080b
-- title:
--   Cut LP on two points: $K(\{u,v\})=d(u,v)$, hence $\mathrm{diam}(S)\le K(S)$
-- statement:
--   Two basic evaluations of the Cut LP (P) of **Section 2.1.1** of Azarmehr–Behnezhad, in the spirit of the overview's examples (Figure 2.1: "the optimal solution of (P) is obtained by setting $x_e=1$ on the path", "$K=n-1=M$"). They use the induced-metric values $K(S)$ of Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$".
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$, and $K(S)$ is the Cut LP value on the metric induced by $S\subseteq V$.
--
--   **Claim.**
--
--   1. For two distinct points $u\ne v$,
--   $$K(\{u,v\})=d(u,v).$$
--   2. For every $S\subseteq V$ and all $u,v\in S$,
--   $$d(u,v)\le K(S),$$
--   i.e. $\operatorname{diam}(S)\le K(S)$.
--
--   Item 1 is the base case of the path example (a single edge). Item 2 follows from it by monotonicity of $K$. Together with $K(S)\le K\le M$, it shows that every pairwise distance is at most $M$, a fact used implicitly in the paper's bounds on distances by $M$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1, Cut LP (P) and path example of Figure 2.1 (pp.2-4); K(S) of Section 4.2 (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_pair_diam {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d) :
    (∀ u v : Fin n, u ≠ v → cutLP d {u, v} = d u v) ∧
    ∀ (S : Finset (Fin n)), ∀ u ∈ S, ∀ v ∈ S, d u v ≤ cutLP d S := by sorry

end MetricTSPSublinear
