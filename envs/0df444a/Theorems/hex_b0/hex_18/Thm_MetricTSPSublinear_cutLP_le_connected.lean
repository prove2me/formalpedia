-- Prove2me | Theorems.hex_b0.hex_18.Thm_MetricTSPSublinear_cutLP_le_connected
-- name    : MetricTSPSublinear.cutLP_le_connected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:07:36.880206+00:00
-- url     : https://prove2.me/theorems/b0181e3a-4c33-571b-ab29-3924a6d9d169
-- title:
--   Lemma 4.4 upper bound, Steiner form: $K(S)\le w(F)$ for any edge set $F$ connecting $S$
-- statement:
--   A Steiner-tree strengthening of the upper bound in **Lemma 4.4** of Azarmehr–Behnezhad. The paper states "$w(T\langle S\rangle)-2D\le K(S)\le w(T\langle S\rangle)$", with the proof of the upper bound: "since $T\langle S\rangle$ spans $S$, we can construct a Hamiltonian cycle of $S$ with length at most $2w(T\langle S\rangle)$. Setting $x_e=1/2$ on the edges of this cycle is a feasible solution of the Cut LP (P)."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$, $S\subseteq V$, and $K(S)$ is the Cut LP value on the metric induced by $S$.
--   2. $F$ is any finite set of pairs, whose edges may use Steiner vertices outside $S$. It connects $S$: any two vertices of $S$ are joined by a path of edges of $F$.
--
--   **Claim.**
--   $$K(S)\le\sum_{\{u,v\}\in F}d(u,v) .$$
--
--   Taking $F=T\langle S\rangle$, the minimal subtree of the MST spanning $S$, recovers the upper bound of Lemma 4.4. The MST plays no role: any Steiner tree for $S$, in particular an optimal one, bounds $K(S)$. Taking $S=V$ and $F$ the MST gives $K\le M$ (Claim 3.2).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 4, Lemma 4.4 upper bound K(S) <= w(T<S>) and its proof (p.14); generalized to arbitrary connecting edge sets

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_le_connected {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (F : Finset (Sym2 (Fin n)))
    (hconn : ∀ u ∈ S, ∀ v ∈ S, (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin n)))).Reachable u v) :
    cutLP d S ≤ ∑ e ∈ F, DoublingMST.edgeCost d e := by sorry

end MetricTSPSublinear
