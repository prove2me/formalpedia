-- Prove2me | Theorems.hex_a3.hex_59.Thm_MetricTSPSublinear_cutLP_cluster_lb
-- name    : MetricTSPSublinear.cutLP_cluster_lb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:53:14.700659+00:00
-- url     : https://prove2.me/theorems/a3599f9f-88cd-54df-8f3b-2c9991783501
-- title:
--   Moat lower bound: $k$ clusters at mutual distance $\ge D$ give $kD\le 2K(S)$
-- statement:
--   A moat-type lower bound for the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad (Section 2.1.1, LP (P); Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$"). It extends the packing bound for $r$-separated sets (platform theorem `MetricTSPSublinear.net_size_via_cutLP`, where the clusters are singletons) to clusters of arbitrary size.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$. A labelling $g:V\to\mathbb N$ partitions $S$ into the clusters $C_\ell=\{v\in S: g(v)=\ell\}$. Let $k=|g(S)|$ be the number of nonempty clusters, and let $D\ge0$ be such that points in different clusters are at distance at least $D$:
--   $$u,v\in S,\ g(u)\ne g(v)\ \Longrightarrow\ d(u,v)\ge D.$$
--
--   **Claim.** If $k\ge2$, then
--   $$k\,D\;\le\;2\,K(S).$$
--
--   So a terminal set that splits into $k$ groups, each at distance at least $D$ from the others, has Cut LP value at least $kD/2$, however large the groups are.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) (p.2); Section 4.2 induced value K(S) (p.14); generalizes the net-size bound for r-separated sets

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_cluster_lb {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (g : Fin n → ℕ) (hL : 2 ≤ (S.image g).card) (D : ℝ) (hD : 0 ≤ D)
    (hsep : ∀ u ∈ S, ∀ v ∈ S, g u ≠ g v → D ≤ d u v) :
    ((S.image g).card : ℝ) * D ≤ 2 * cutLP d S := by sorry

end MetricTSPSublinear
