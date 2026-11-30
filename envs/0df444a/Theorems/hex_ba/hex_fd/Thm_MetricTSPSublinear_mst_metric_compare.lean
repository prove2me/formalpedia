-- Prove2me | Theorems.hex_ba.hex_fd.Thm_MetricTSPSublinear_mst_metric_compare
-- name    : MetricTSPSublinear.mst_metric_compare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:16:48.661373+00:00
-- url     : https://prove2.me/theorems/bafd35e7-8605-500d-9d93-fbb69845dad2
-- title:
--   MST under metric distortion: $M_d\le M_{d'}\le c\,M_d$
-- statement:
--   The minimum spanning tree weight $M$ under multiplicative distortion of the distances. Together with `cutLP_metric_compare` (for $K$) and `tsp_metric_compare` (for $\mathrm{TSP}$), it shows that all three quantities in Claims 3.2–3.3 of Azarmehr–Behnezhad move by at most a factor $c$ when the metric is distorted by $c$. Such distortion occurs when the algorithms work with rounded or approximate distances (Section 9).
--
--   **Setting.** Let $d,d'$ be nonnegative cost functions on $V=\{0,\dots,n-1\}$ and $c\ge0$ with
--   $$d(u,v)\le d'(u,v)\le c\,d(u,v)\qquad\text{for all }u,v .$$
--   Let $M_d$ be the minimum weight of a spanning tree of the complete graph on $V$, where the edge $\{u,v\}$ weighs $\min(d(u,v),d(v,u))$.
--
--   **Claim.**
--   $$M_d\;\le\;M_{d'}\;\le\;c\,M_d .$$
--
--   **Formalization Note.** If the complete graph has no spanning tree, which happens only for $n=0$, both MST values are the infimum of the empty set, namely $0$, and the claim is trivial.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claims 3.2-3.3 and Section 9 (rounded distances)

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_metric_compare {n : ℕ} (d d' : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd0 : ∀ u v, 0 ≤ d u v) (hle : ∀ u v, d u v ≤ d' u v) (hle' : ∀ u v, d' u v ≤ c * d u v) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight d' ∧
      DoublingMST.mstWeight d' ≤ c * DoublingMST.mstWeight d := by
  sorry

end MetricTSPSublinear
