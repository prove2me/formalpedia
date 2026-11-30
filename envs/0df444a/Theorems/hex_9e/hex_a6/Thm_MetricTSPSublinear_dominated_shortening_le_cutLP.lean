-- Prove2me | Theorems.hex_9e.hex_a6.Thm_MetricTSPSublinear_dominated_shortening_le_cutLP
-- name    : MetricTSPSublinear.dominated_shortening_le_cutLP
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:36:49.338021+00:00
-- url     : https://prove2.me/theorems/9ea61c97-f7e5-540b-a5c1-78fd36621bd6
-- title:
--   $w(T^*)\le K$: a dominated shortening weighs at most the Cut LP value
-- statement:
--   The inequality $w(T^*)\le K$ from the overview of Azarmehr–Behnezhad (Section 2.1.2): "We further show that $w(T^*)\le K$." Here $T^*$ is a maximum-weight dominated MST shortening. The proof is the dual-solution construction of Section 2.1.3: "For every edge $e\in T'$, let $A$ and $B$ be the vertices of the two connected components of $T'\setminus e$. The dual solution corresponding to $T'$ assigns $y_A=w_{T'}(e)$. Observe that this solution is feasible ... if the MST shortening is dominated."
--
--   **Setting.**
--
--   1. $d$ is a metric on the finite set $V=\{0,\dots,n-1\}$, and $K$ is the value of the Cut LP (P) on $V$.
--   2. $E$ is a forest on $V$: a set of non-loop pairs whose graph is acyclic. In the paper, $E$ is the edge set of an MST $T$.
--   3. $w'$ assigns weights $w'(e)\ge0$ to the edges of $E$. For $u,v\in V$, $d_{T'}(u,v)$ is the total $w'$-weight of the edges of $E$ on the $u$–$v$ path, that is, the edges whose removal disconnects $u$ from $v$.
--   4. Domination: $d_{T'}(u,v)\le d(u,v)$ for all $u,v$.
--
--   **Claim.**
--   $$w(T')=\sum_{e\in E}w'(e)\;\le\;K .$$
--
--   In particular, every dominated shortening $T'$ of an MST, and so the optimum $T^*$, has weight at most $K$. Together with the converse direction (Lemma 4.3: some dominated shortening has weight at least $2K-M$), this links estimating $w(T^*)$ to estimating $K$.
--
--   **Formalization Note** The upper bound $w'(e)\le w_T(e)$ of a shortening is not needed, and $E$ need not be spanning or minimum. The path is described by its separating edges (`pathEdges`, `treeDist`). Acyclicity is Mathlib's `SimpleGraph.IsAcyclic` for the graph `fromEdgeSet E`.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.2 ('We further show that w(T*) <= K', p.4) and Section 2.1.3 dual of a shortening (pp.4-5)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_39.hex_83.Def_MetricTSPSublinear_treeDist

namespace MetricTSPSublinear

theorem dominated_shortening_le_cutLP {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (E : Finset (Sym2 (Fin n))) (hloop : ∀ e ∈ E, ¬ e.IsDiag)
    (hE : (SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))).IsAcyclic)
    (w' : Sym2 (Fin n) → ℝ) (hw : ∀ e ∈ E, 0 ≤ w' e) (hdom : ∀ u v, treeDist E w' u v ≤ d u v) :
    ∑ e ∈ E, w' e ≤ cutLP d Finset.univ := by sorry

end MetricTSPSublinear
