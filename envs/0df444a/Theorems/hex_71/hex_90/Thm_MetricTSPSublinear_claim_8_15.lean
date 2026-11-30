-- Prove2me | Theorems.hex_71.hex_90.Thm_MetricTSPSublinear_claim_8_15
-- name    : MetricTSPSublinear.claim_8_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:32:06.882054+00:00
-- url     : https://prove2.me/theorems/719001dc-db11-487f-a502-4c5f490a8026
-- title:
--   Claim 8.15: $\sum_P m_P \le 2M$ for port-rooted forests
-- statement:
--   The key inequality in the proof of **Claim 8.15** of Azarmehr–Behnezhad: port-rooted forests cost at most twice the MST. (Claim 8.15 itself bounds the total core length of contracted cells by $2M/Q+o(M)$; this inequality, $\sum_{P}m_P\le 2M$, is the step that bounds the number of MSF-heavy interval cells.)
--
--   Let $d$ be a distance function on the points $V=\{0,\dots,n-1\}$, and let $C$ be a weighted tree (the *core*) on the nodes $\{0,\dots,m-1\}$ with path metric $d_C$. Each point $v$ is mapped to a core node $q_v$, and the map is non-expanding: $d_C(q_u,q_v)\le d(u,v)$ for all $u,v$. The core is cut into *cells*: each cell $P$ is a connected node set $\mathrm{nodes}(P)$, every core edge lies in exactly one cell, and each point $v$ belongs to a cell $\mathrm{cell}(v)$ with $q_v\in \mathrm{nodes}(\mathrm{cell}(v))$. Write $V_P$ for the points of cell $P$. The *ports* $\partial P$ of $P$ are its nodes that also belong to another cell.
--
--   The *port-rooted minimum spanning forest* of $P$ has weight $m_P$: the minimum weight of a forest spanning $V_P\cup\partial P$ in which every component contains exactly one port. An edge between points $u,v\in V_P$ weighs $d(u,v)$, and an edge between a point $v$ and a port $p$ weighs $d_C(q_v,p)$.
--
--   Let $T$ be a minimum spanning tree of $(V,d)$ with weight $M$. Then for every finite family $\mathcal S$ of cells, none of which contains all the points,
--   $$\sum_{P\in\mathcal S} m_P \;\le\; 2M .$$
--
--   In the paper (p.33), this bound shows that there are at most $2M/(Q\ell)$ MSF-heavy interval cells (those with $m_P\ge Q\ell$), whose total core length is therefore at most $2M/Q$.
--
--   **Formalization Note** The core tree, cells, ports and $m_P$ are those of the published definition module `MTSPR_MATH3` (`MTSPPM.mP`). $m_P$ is the infimum over the finitely many port-rooted spanning forests of the cell. The symmetrised edge cost $\min(d(u,v),d(v,u))$ is used for point–point edges.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, p.33, proof of Claim 8.15 (the inequality sum_P m_P <= 2M; m_P defined on p.22)

import Mathlib
import Definitions.hex_99.hex_35.Def_MTSPR_MATH3

open scoped Classical

namespace MetricTSPSublinear

theorem claim_8_15 {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : TreeCoverLB.WeightedTree (Fin m))
    (q : Fin n → Fin m) {ι : Type} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)
    (hconn : ∀ P, (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! P, a ∈ cellNodes P ∧ b ∈ cellNodes P)
    (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v)
    {E : Finset (Sym2 (Fin n))} (hE : DoublingMST.IsMSTOf d Finset.univ E)
    (𝒮 : Finset ι) (h𝒮 : ∀ P ∈ 𝒮, ∃ v, cell v ≠ P) :
    ∑ P ∈ 𝒮, MTSPPM.mP d K q cellNodes cell P ≤ 2 * DoublingMST.treeWeight d E := by sorry

end MetricTSPSublinear
