-- Prove2me | Theorems.hex_be.hex_16.Thm_MetricTSPSublinear_cutLP_union_le
-- name    : MetricTSPSublinear.cutLP_union_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:54:56.240911+00:00
-- url     : https://prove2.me/theorems/be16adb6-f495-44f9-8638-e23853ae7d75
-- title:
--   Gluing the Cut LP: $K(S\cup T)\le K(S)+K(T)+d(s,t)$
-- statement:
--   A gluing inequality for the induced Cut LP values $K(S)$ of Azarmehr–Behnezhad (Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$"). It is the LP counterpart of merging two local solutions with one connecting edge, as in the merging step of Claim 6.1 and the terminal refinement of Section 2.2.1, where $K(S\cup N)$ is compared with $K(S)$.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$. For $S\subseteq V$, $K(S)$ is the optimal value of the Cut LP (P) of Section 2.1.1 on the metric induced by $S$:
--   $$K(S)=\min\Big\{\sum_{\{u,v\}\subseteq S} d(u,v)\,x_{uv}\;:\;x\ge0,\ \sum_{e\in\delta_S(A)}x_e\ge1\ \text{for all }\emptyset\ne A\subsetneq S\Big\}.$$
--
--   **Claim.** For any vertex sets $S,T\subseteq V$ and any points $s\in S$, $t\in T$,
--   $$K(S\cup T)\;\le\;K(S)+K(T)+d(s,t).$$
--
--   So the Cut LP value is subadditive across a union, up to the length of one edge joining the two parts. With $T=\{t\}$ it gives $K(S\cup\{t\})\le K(S)+d(t,S)$, so adding a terminal increases $K$ by at most its distance to the current set.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P); Section 2.2.1 terminal refinement; Section 4.2 K(S); Claim 6.1 merging step

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_union_le {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S T : Finset (Fin n)) (s t : Fin n) (hs : s ∈ S) (ht : t ∈ T) :
    cutLP d (S ∪ T) ≤ cutLP d S + cutLP d T + d s t := by sorry

end MetricTSPSublinear
