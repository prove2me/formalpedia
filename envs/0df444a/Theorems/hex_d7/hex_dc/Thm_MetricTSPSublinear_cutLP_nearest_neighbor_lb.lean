-- Prove2me | Theorems.hex_d7.hex_dc.Thm_MetricTSPSublinear_cutLP_nearest_neighbor_lb
-- name    : MetricTSPSublinear.cutLP_nearest_neighbor_lb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:42:14.897221+00:00
-- url     : https://prove2.me/theorems/d7dcc4b5-e991-5a41-b02f-0672b59da555
-- title:
--   Nearest-neighbour lower bound: $\tfrac12\sum_{v\in S}d(v,S\setminus v)\le K(S)$
-- statement:
--   A nearest-neighbour lower bound for the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad (Section 2.1.1, LP (P); Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$"). It generalizes the packing bound for $r$-separated sets (the platform theorem `MetricTSPSublinear.net_size_via_cutLP`: $|N|\,r\le 2K(N)$ for an $r$-separated set $N$) from a uniform separation $r$ to individual nearest-neighbour distances.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$. Let $f$ assign to each $v\in S$ a nearest other point of $S$: $f(v)\in S$, $f(v)\ne v$, and
--   $$d(v,f(v))\le d(v,u)\qquad\text{for all }u\in S\setminus\{v\}.$$
--   Write $\rho(v)=d(v,f(v))=d(v,S\setminus\{v\})$.
--
--   **Claim.**
--   $$\frac12\sum_{v\in S}\rho(v)\;\le\;K(S).$$
--
--   When $S$ is $r$-separated, every $\rho(v)$ exceeds $r$, and this gives the net-size bound $|S|\,r\le2K(S)$. Since $K(S)\le K\le M$, the nearest-neighbour distances of any terminal set sum to at most $2M$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P) (p.2); Section 4.2 induced value K(S) (p.14); generalizes the net-size bound |N| r ≤ 2K used for r-nets

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_nearest_neighbor_lb {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (f : Fin n → Fin n) (hfS : ∀ v ∈ S, f v ∈ S) (hfne : ∀ v ∈ S, f v ≠ v)
    (hmin : ∀ v ∈ S, ∀ u ∈ S, u ≠ v → d v (f v) ≤ d v u) :
    (1 / 2 : ℝ) * ∑ v ∈ S, d v (f v) ≤ cutLP d S := by sorry

end MetricTSPSublinear
