-- Prove2me | Theorems.hex_d0.hex_3e.Thm_MetricTSPSublinear_cutLP_le_half_cycle
-- name    : MetricTSPSublinear.cutLP_le_half_cycle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:07.568064+00:00
-- url     : https://prove2.me/theorems/d03eced0-0b06-5c07-8f0f-7168bd366517
-- title:
--   Claim 3.3 / Lemma 4.4: $K(S)\le\frac12 w(\text{closed walk through }S)$
-- statement:
--   The half-cycle feasibility step used in **Claim 3.3** and **Lemma 4.4** of Azarmehr–Behnezhad. In Claim 3.3: "a Hamiltonian cycle traverses any cut at least twice. Therefore, setting $x_e=\frac12$ on the cycle yields a feasible solution of (P), and $K\le\frac12\mathrm{TSP}$." In Lemma 4.4: "we can construct a Hamiltonian cycle of $S$ with length at most $2w(T\langle S\rangle)$. Setting $x_e=1/2$ on the edges of this cycle is a feasible solution of the Cut LP (P)."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$, $S\subseteq V$, and $K(S)$ is the Cut LP value on the metric induced by $S$.
--   2. $v_0,v_1,\dots,v_{k-1}$ is a cyclic sequence of vertices (indices mod $k$) whose set of vertices is exactly $S$. It need not be injective, so it may be any closed walk visiting exactly the vertices of $S$.
--
--   **Claim.**
--   $$K(S)\le\frac12\sum_{i=0}^{k-1}d(v_i,v_{i+1}) .$$
--
--   With a Hamiltonian cycle of $V$ this is $K\le\frac12\mathrm{TSP}$ (Claim 3.3). With a Hamiltonian cycle of $S$ of length at most $2w(T\langle S\rangle)$, it gives the upper bound $K(S)\le w(T\langle S\rangle)$ of Lemma 4.4.
--
--   **Formalization Note** The successor of index $i$ is `finRotate k i`, i.e. $i+1$ mod $k$, and the sequence is a function `f : Fin k → Fin n` whose range is $S$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, proof of Claim 3.3 'setting x_e = 1/2 on the cycle yields a feasible solution of (P)' (p.11) and proof of Lemma 4.4 upper bound (p.14)

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem cutLP_le_half_cycle {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (S : Finset (Fin n)) (k : ℕ) (f : Fin k → Fin n)
    (hS : ∀ v, v ∈ S ↔ ∃ i, f i = v) :
    cutLP d S ≤ (1 / 2) * ∑ i, d (f i) (f (finRotate k i)) := by sorry

end MetricTSPSublinear
