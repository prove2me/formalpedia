-- Prove2me | Theorems.hex_b2.hex_1d.Thm_MetricTSPSublinear_cutLP_cut_decomposition_exact
-- name    : MetricTSPSublinear.cutLP_cut_decomposition_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:53:44.741713+00:00
-- url     : https://prove2.me/theorems/b21dc0a8-d388-5cd0-a3d0-849ba46df5a1
-- title:
--   Cut decompositions with a 2-crossing tour: $K(S)=\sum_i\lambda_i$
-- statement:
--   An exact evaluation of the induced Cut LP value $K(S)$ of Azarmehr–Behnezhad (Section 2.1.1, LP (P); Section 4.2: "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$") for metrics that decompose into cut metrics compatible with a tour. Primal and dual certificates meet. It explains the overview's worked example (Figure 2.1, the path: "$K=n-1=M$") and covers the other standard examples.
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$ and $S\subseteq V$.
--
--   1. *Cut decomposition.* Let $A_1,\dots,A_m$ be proper nonempty subsets of $S$, with weights $\lambda_i\ge0$, such that for all $u,v\in S$
--   $$d(u,v)=\sum_{i:\ A_i\text{ separates }u,v}\lambda_i .$$
--   2. *A compatible tour.* Let $f(0),\dots,f(k-1)$ list the points of $S$ cyclically (every point of $S$ appears), such that each $A_i$ is crossed by exactly two consecutive pairs $\{f(j),f(j+1)\}$, indices mod $k$.
--
--   **Claim.**
--   $$K(S)=\sum_{i=1}^m\lambda_i .$$
--
--   Examples:
--
--   - Points on a line with the prefix cuts and the tour that sweeps out and back give $K=$ length of the line segment.
--   - Points on a cycle with arc cuts give half the circumference.
--   - A star metric $d(u,v)=r_u+r_v$, with the singletons $\{v\}$ and weights $r_v$ and any tour, gives $K=\sum_vr_v$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.1.1 Cut LP (P), dual (D) and the path example of Figure 2.1 (pp.2-4); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_cut_decomposition_exact {n m k : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (A : Fin m → Finset (Fin n)) (lam : Fin m → ℝ)
    (hA : ∀ i, A i ⊆ S ∧ (A i).Nonempty ∧ A i ≠ S) (hlam : ∀ i, 0 ≤ lam i)
    (hdec : ∀ u ∈ S, ∀ v ∈ S,
      d u v = ∑ i ∈ Finset.univ.filter (fun i => u ∈ A i ∧ v ∉ A i ∨ v ∈ A i ∧ u ∉ A i), lam i)
    (f : Fin k → Fin n) (hf : ∀ v, v ∈ S ↔ ∃ j, f j = v)
    (hcross : ∀ i, (Finset.univ.filter (fun j => f j ∈ A i ∧ f (finRotate k j) ∉ A i ∨
      f (finRotate k j) ∈ A i ∧ f j ∉ A i)).card = 2) :
    cutLP d S = ∑ i, lam i := by sorry

end MetricTSPSublinear
