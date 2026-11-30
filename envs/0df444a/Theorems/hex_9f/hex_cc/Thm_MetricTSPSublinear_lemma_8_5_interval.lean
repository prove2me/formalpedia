-- Prove2me | Theorems.hex_9f.hex_cc.Thm_MetricTSPSublinear_lemma_8_5_interval
-- name    : MetricTSPSublinear.lemma_8_5_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:36:32.502618+00:00
-- url     : https://prove2.me/theorems/9fccdfb1-0ea4-5013-8d6c-ef25764dec2f
-- title:
--   Lemma 8.5 (first part): $K_P\ge w(P)$ for interval cells
-- statement:
--   The first part of **Lemma 8.5** of Azarmehr–Behnezhad: for an interval cell $P$, the best local solution has weight at least the core length, $K_P\ge w(P)$. Paper, p.27: "take the original core interval and place each vertex $v\in V_P$ at $q_v$. This tree satisfies (9) and has weight $w(P)$, and hence $K_P\ge w(P)$."
--
--   **Setting.** Let $d$ be a distance on the points $\{0,\dots,n-1\}$ and let $C$ be a weighted tree (the core) on the nodes $\{0,\dots,m-1\}$ with path metric $d_C$. The points map to core nodes by a non-expanding map $v\mapsto q_v$: $d_C(q_u,q_v)\le d(u,v)$. Every leaf of $C$ is the image of some point. The core is divided into cells: each cell is a connected node set, every core edge lies in exactly one cell, and each point $v$ lies in a cell $\mathrm{cell}(v)$ with $q_v$ among its nodes. The ports $\partial P$ are the nodes of $P$ that also belong to another cell. $P$ is an *interval cell* with ends $p_1,p_2$: its nodes are exactly those of the core path from $p_1$ to $p_2$.
--
--   **Local solutions** (constraints (9)). A local solution of $P$ is a weighted tree $t$ together with placements $v\mapsto e_v$ of the points of $P$ and $p\mapsto e_p$ of the core nodes, such that:
--
--   1. $d_t(e_u,e_v)\le d(u,v)$ for all points $u,v$ of $P$;
--   2. $d_t(e_v,e_p)\le d_C(q_v,p)$ for every point $v$ of $P$ and every port $p\in\partial P$;
--   3. $d_t(e_p,e_{p'})\le d_C(p,p')$ for all ports $p,p'\in\partial P$;
--   4. every leaf of $t$ is the placement of a point of $P$ or of a port.
--
--   **Lemma.** There is a local solution of $P$ of total weight exactly $w(P)=d_C(p_1,p_2)$. Consequently every upper bound $K_P$ on the weights of local solutions satisfies
--   $$K_P\;\ge\;w(P)=d_C(p_1,p_2).$$
--
--   This is the starting point of the analysis of regular cells: it shows that the local solution of each interval cell recovers at least the length of the core inside it.
--
--   **Formalization Note** The core tree, cells and constraints (9) are those of the published definition module `MTSPR_MATH2` (`MTSPRC.Feasible`, `MTSPRC.IsInterval`). The leaf condition 4 is the one needed by the gluing argument of Claim 6.1.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.1.1, Lemma 8.5, first paragraph of the proof (p.27); constraints (9) of Section 6

import Mathlib
import Definitions.hex_79.hex_dc.Def_MTSPR_MATH2

open scoped Classical

namespace MetricTSPSublinear

theorem lemma_8_5_interval {n m : ℕ} (d : Fin n → Fin n → ℝ) (K : TreeCoverLB.WeightedTree (Fin m)) (q : Fin n → Fin m)
    {ι : Type} (cellNodes : ι → Finset (Fin m)) (cell : Fin n → ι)
    (P : ι) (p₁ p₂ : Fin m) (hI : MTSPRC.IsInterval K cellNodes P p₁ p₂)
    (hconn : (K.G.induce (cellNodes P : Set (Fin m))).Preconnected)
    (hedge : ∀ a b, K.G.Adj a b → ∃! R, a ∈ cellNodes R ∧ b ∈ cellNodes R)
    (hcell : ∀ v, q v ∈ cellNodes (cell v))
    (hleafK : ∀ c, (∀ y₁ y₂, K.G.Adj c y₁ → K.G.Adj c y₂ → y₁ = y₂) → ∃ s, q s = c)
    (hq : ∀ u v, K.dist (q u) (q v) ≤ d u v) :
    (∃ (k : ℕ) (t : TreeCoverLB.WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      MTSPRC.Feasible d K q cellNodes cell P t ev ep ∧ ∑ e ∈ t.G.edgeFinset, t.w e = K.dist p₁ p₂) ∧
    ∀ KP : ℝ, (∀ (k : ℕ) (t : TreeCoverLB.WeightedTree (Fin k)) (ev : Fin n → Fin k) (ep : Fin m → Fin k),
      MTSPRC.Feasible d K q cellNodes cell P t ev ep → ∑ e ∈ t.G.edgeFinset, t.w e ≤ KP) →
      K.dist p₁ p₂ ≤ KP := by sorry

end MetricTSPSublinear
