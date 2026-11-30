-- Prove2me | Theorems.hex_d2.hex_41.Thm_MetricTSPSublinear_mst_union_le
-- name    : MetricTSPSublinear.mst_union_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:41:28.696966+00:00
-- url     : https://prove2.me/theorems/d241e277-7b2a-5603-a000-fd7ae94d847c
-- title:
--   Spanning-tree gluing: $M(S\cup T)\le M(S)+M(T)+d(s,t)$
-- statement:
--   Gluing spanning trees. If the point set splits into two disjoint parts $S$ and $T$, a spanning tree of the whole is obtained from spanning trees of the parts plus one connecting edge. This is the MST counterpart of `cutLP_union_le` ($K$) and `tsp_union_le` ($\mathrm{TSP}$, where the connection is paid twice). It is the elementary gluing estimate behind the component-wise accounting for $M$ in Azarmehr–Behnezhad (Sections 5 and 8; cf. Claim 3.2).
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$. Let $\iota_1:\{0,\dots,m_1-1\}\to V$ and $\iota_2:\{0,\dots,m_2-1\}\to V$ be injective maps whose images $S$ and $T$ are disjoint and together cover $V$. Write $M(\cdot)$ for minimum spanning tree weight, and $d_{\iota_k}$ for the induced metrics on the parts.
--
--   **Claim.** For every $a<m_1$ and $b<m_2$,
--   $$M(V)\;\le\;M(d_{\iota_1})+M(d_{\iota_2})+d\bigl(\iota_1(a),\iota_2(b)\bigr).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.2 and component-wise MST accounting (Sections 5, 8)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_union_le {n m₁ m₂ : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι₁ : Fin m₁ → Fin n) (ι₂ : Fin m₂ → Fin n) (hι₁ : Function.Injective ι₁)
    (hι₂ : Function.Injective ι₂) (hdisj : ∀ i j, ι₁ i ≠ ι₂ j)
    (hcov : ∀ u, (∃ j, ι₁ j = u) ∨ (∃ j, ι₂ j = u)) (a : Fin m₁) (b : Fin m₂) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight (fun i j => d (ι₁ i) (ι₁ j)) +
      DoublingMST.mstWeight (fun i j => d (ι₂ i) (ι₂ j)) + d (ι₁ a) (ι₂ b) := by
  sorry

end MetricTSPSublinear
