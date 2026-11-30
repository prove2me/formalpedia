-- Prove2me | Theorems.hex_d8.hex_b4.Thm_MetricTSPSublinear_mst_le_connected
-- name    : MetricTSPSublinear.mst_le_connected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:45:29.023127+00:00
-- url     : https://prove2.me/theorems/d8b40072-7a32-53c6-a628-98988289e32d
-- title:
--   $M\le w(F)$ for every connected spanning edge set $F$
-- statement:
--   The minimum spanning tree weight is at most the weight of every connected spanning edge set: a connected subgraph contains a spanning tree, obtained by repeatedly deleting an edge on a circuit. This is the standard tool for bounding $M$ from above by exhibiting any connected structure (a union of trees, the image of a tree under a contraction, a tour minus nothing, etc.), as is done repeatedly in the MST estimates behind Claim 3.2 of Azarmehr–Behnezhad and in its uses in Sections 5 and 8.
--
--   **Setting.** Let $d$ be a cost function on $V=\{0,\dots,n-1\}$ whose edge weights $w_d(\{u,v\})=\min(d(u,v),d(v,u))$ are nonnegative. Let $F$ be a set of edges of the complete graph on $V$ that connects all vertices: any two vertices are joined by a walk using only edges of $F$.
--
--   **Claim.**
--   $$M(d)\;\le\;\sum_{e\in F}w_d(e).$$
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.2 (Section 3) and MST upper bounds in Sections 5, 8; cf. Cook et al., Combinatorial Optimization, Lemma 2.1

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem mst_le_connected {n : ℕ} (d : Fin n → Fin n → ℝ) (hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e)
    (F : Finset (Sym2 (Fin n))) (hF : (DoublingMST.completeGraph n).SpanConnected F) :
    DoublingMST.mstWeight d ≤ DoublingMST.treeWeight d F := by
  sorry

end MetricTSPSublinear
