-- Prove2me | Theorems.hex_7d.hex_e8.Thm_MetricTSPSublinear_mst_contraction_le
-- name    : MetricTSPSublinear.mst_contraction_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:57:13.524833+00:00
-- url     : https://prove2.me/theorems/7de8f79d-cf4a-529f-a25d-5f8e6d544b0d
-- title:
--   Contractions do not increase the MST weight
-- statement:
--   Contracting a metric space does not increase the minimum spanning tree weight. When Azarmehr–Behnezhad contract points to representatives or clusters to single vertices (Sections 5 and 8), the MST of the contracted instance is at most the original $M$. This is the MST counterpart of `tsp_contraction_le` ($\mathrm{TSP}$) and `cutLP_lipschitz_image` ($K$). Unlike restriction to a subset, where only $M(S)\le2M(V)$ holds (`mst_restrict_le_two`), contraction loses nothing.
--
--   **Setting.** Let $d$ be a cost function on $V=\{0,\dots,n-1\}$ with $n\ge1$, and let $d'$ be a metric on $W=\{0,\dots,m-1\}$. Let $\varphi:V\to W$ be surjective and $1$-Lipschitz:
--   $$d'(\varphi(u),\varphi(v))\le d(u,v)\qquad\text{for all }u,v .$$
--
--   **Claim.**
--   $$M(W,d')\;\le\;M(V,d).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, contraction to representatives (Sections 5, 8); cf. Claim 3.2

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_contraction_le {n m : ℕ} (hn : 1 ≤ n) (d : Fin n → Fin n → ℝ) (d' : Fin m → Fin m → ℝ)
    (hd' : DoublingMST.IsMetric d') (φ : Fin n → Fin m) (hφ : Function.Surjective φ)
    (hlip : ∀ u v, d' (φ u) (φ v) ≤ d u v) :
    DoublingMST.mstWeight d' ≤ DoublingMST.mstWeight d := by
  sorry

end MetricTSPSublinear
