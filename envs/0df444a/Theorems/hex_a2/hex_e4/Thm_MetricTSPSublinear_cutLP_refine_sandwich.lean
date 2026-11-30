-- Prove2me | Theorems.hex_a2.hex_e4.Thm_MetricTSPSublinear_cutLP_refine_sandwich
-- name    : MetricTSPSublinear.cutLP_refine_sandwich
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:31:09.426101+00:00
-- url     : https://prove2.me/theorems/a2e47471-1171-53f0-b056-2d431da601ce
-- title:
--   Refinement sandwich: $K(S)\le K(S\cup N)\le K(S)+\sum_{v\in N}d(v,S)$
-- statement:
--   A sandwich bound for terminal refinement in terms of the induced Cut LP values $K(S)$ of Azarmehr–Behnezhad. Section 2.2.1 refines a terminal set $S$ by adding a set $N$ of new terminals and compares $K(S\cup N)$ with $K(S)$; Section 4.2 defines "$K(S)$ is the optimal value of the Cut LP on the metric induced by a vertex set $S$".
--
--   **Setting.** $d$ is a metric on $V=\{0,\dots,n-1\}$, and $S,N\subseteq V$. Let $f:V\to V$ assign to each new terminal $v\in N$ a point $f(v)\in S$, for example a nearest point of $S$.
--
--   **Claim.**
--   $$K(S)\;\le\;K(S\cup N)\;\le\;K(S)+\sum_{v\in N} d\big(v,f(v)\big).$$
--
--   In particular, taking $f(v)$ to be a nearest point of $S$ gives $K(S\cup N)\le K(S)+\sum_{v\in N}d(v,S)$. So adding terminals never decreases the Cut LP value, and increases it by at most the total distance of the new terminals to the old set.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 2.2.1 terminal refinement (comparison of K(S∪N) with K(S)); Section 4.2 induced value K(S) (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_refine_sandwich {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S N : Finset (Fin n)) (f : Fin n → Fin n) (hf : ∀ v ∈ N, f v ∈ S) :
    cutLP d S ≤ cutLP d (S ∪ N) ∧ cutLP d (S ∪ N) ≤ cutLP d S + ∑ v ∈ N, d v (f v) := by sorry

end MetricTSPSublinear
