-- Prove2me | Theorems.hex_6f.hex_5b.Thm_MetricTSPSublinear_tsp_union_le
-- name    : MetricTSPSublinear.tsp_union_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:34:42.836067+00:00
-- url     : https://prove2.me/theorems/6f5bef11-77f8-5a5c-82cd-d570ed0d9b74
-- title:
--   Tour gluing: $\mathrm{TSP}(S\cup T)\le\mathrm{TSP}(S)+\mathrm{TSP}(T)+2d(s,t)$
-- statement:
--   Subadditivity of the optimal tour: two point sets $S$ and $T$ that together cover the instance can be toured for at most the sum of their optimal tours plus twice the distance between any chosen pair $s\in S$, $t\in T$. This is the TSP counterpart of the Cut LP estimate `cutLP_union_le` ($K(S\cup T)\le K(S)+K(T)+d(s,t)$). It is the elementary gluing step behind combining tours of pieces, as in the component-wise estimates of Azarmehr–Behnezhad (Sections 5 and 8).
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$. Let $\iota_1:\{0,\dots,m_1-1\}\to V$ and $\iota_2:\{0,\dots,m_2-1\}\to V$ be maps whose images $S$ and $T$ cover $V$. Write $d_{\iota_k}(i,j)=d(\iota_k(i),\iota_k(j))$ for the induced instances.
--
--   **Claim.** For all $a<m_1$ and $b<m_2$,
--   $$\mathrm{TSP}(d)\;\le\;\mathrm{TSP}(d_{\iota_1})+\mathrm{TSP}(d_{\iota_2})+2\,d\bigl(\iota_1(a),\iota_2(b)\bigr).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3) and component-wise tour estimates of Sections 5, 8

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

namespace MetricTSPSublinear

theorem tsp_union_le {n m₁ m₂ : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι₁ : Fin m₁ → Fin n) (ι₂ : Fin m₂ → Fin n) (hcov : ∀ u, (∃ j, ι₁ j = u) ∨ (∃ j, ι₂ j = u))
    (a : Fin m₁) (b : Fin m₂) :
    MetricTSP.tspOpt d ≤ MetricTSP.tspOpt (fun i j => d (ι₁ i) (ι₁ j)) +
      MetricTSP.tspOpt (fun i j => d (ι₂ i) (ι₂ j)) + 2 * d (ι₁ a) (ι₂ b) := by
  sorry

end MetricTSPSublinear
