-- Prove2me | Theorems.hex_a2.hex_2c.Thm_MetricTSPSublinear_cutLP_net_insert_le
-- name    : MetricTSPSublinear.cutLP_net_insert_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:33:50.812292+00:00
-- url     : https://prove2.me/theorems/a22c2859-5ef2-5f83-ad69-382199f0c3cc
-- title:
--   Cut LP net extension: $K(S)\le K(N)+\sum_{v\in S\setminus N}d(v,r(v))$
-- statement:
--   The Cut LP (subtour-elimination) value of a point set exceeds that of a net by at most the total distance from the remaining points to their representatives. This is the $K$-counterpart of `mst_net_insert_le` ($M$) and `tsp_net_insert_le` ($\mathrm{TSP}$, with factor $2$), so all three quantities of Claims 3.2–3.3 of Azarmehr–Behnezhad obey the same net-extension bound up to constants. Such bounds are what the paper's reductions to nets and representatives (Sections 5 and 8) rely on.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$, and let $N\subseteq S\subseteq V$ be finite sets. Let $K(\cdot)$ denote the Cut LP value. Let $r:V\to V$ assign to every $v\in S\setminus N$ a representative $r(v)\in N$.
--
--   **Claim.**
--   $$K(S)\;\le\;K(N)+\sum_{v\in S\setminus N}d\bigl(v,r(v)\bigr).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Cut LP (Section 3, eq. defining K) and net/representative reductions (Sections 5, 8)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_net_insert_le {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (N S : Finset (Fin n)) (hNS : N ⊆ S) (r : Fin n → Fin n) (hr : ∀ v ∈ S \ N, r v ∈ N) :
    cutLP d S ≤ cutLP d N + ∑ v ∈ S \ N, d v (r v) := by
  sorry

end MetricTSPSublinear
