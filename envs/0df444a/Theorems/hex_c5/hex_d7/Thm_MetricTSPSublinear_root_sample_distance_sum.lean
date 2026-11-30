-- Prove2me | Theorems.hex_c5.hex_d7.Thm_MetricTSPSublinear_root_sample_distance_sum
-- name    : MetricTSPSublinear.root_sample_distance_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:03:24.073824+00:00
-- url     : https://prove2.me/theorems/c5d763d1-4f97-5f1c-859e-be5f6984fe3a
-- title:
--   Sec 9.2.1: $\sum_v d(v,S_{\mathrm{root}})\le 2kM$ except with probability $n e^{-ks/n}$
-- statement:
--   The bound $b=\sum_v d(v,S_{\mathrm{root}})=\tilde O(n^{a_0}M)$ from Section 9.2.1 of Azarmehr–Behnezhad (estimating $A$): "note that the metric has a Hamiltonian cycle of length at most $2M$. Divide the Hamiltonian cycle into subpaths by cutting it at the vertices of $S_{\mathrm{root}}$. For a vertex $v$, we bound $d(v,S_{\mathrm{root}})$ by the length of the subpath that includes it. Since $S_{\mathrm{root}}$ includes a vertex sample of size $n^{1-a_0}$, with high probability, at least one in every $\tilde O(n^{a_0})$ consecutive vertices of the Hamiltonian cycle is in $S_{\mathrm{root}}$. Therefore, $\sum_v b_v=\sum_v d(v,S_{\mathrm{root}})\le\tilde O(n^{a_0}M)$."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$ with MST weight $M$.
--   2. Let $1\le k\le n$ and $s\ge0$. A sample is a sequence $u=(u_1,\dots,u_s)$ of $s$ points of $V$, chosen independently and uniformly, and $S_u=\{u_1,\dots,u_s\}$.
--
--   **Claim.** The number of samples $u\in V^s$ for which **not**
--   $$S_u\neq\emptyset\quad\text{and}\quad\sum_{v\in V}d(v,S_u)\le 2kM$$
--   is at most $n\cdot n^s\,e^{-ks/n}$. Equivalently, for a uniformly random sample,
--   $$\Pr\Big[\sum_{v}d(v,S_u)>2kM\Big]\le n\,e^{-ks/n}.$$
--
--   With $s=n^{1-a_0}$ and $k=C\,n^{a_0}\log n$, the failure probability is at most $n^{1-C}$. So $b=\sum_v d(v,S_{\mathrm{root}})\le 2Cn^{a_0}\log n\cdot M$ with high probability, because $S_{\mathrm{root}}$ contains such a sample.
--
--   **Formalization Note** The event is written with `Finset.inf'` over the image of the sample. Counting over $V^s$ (`Fin s → Fin n`) is the uniform probability space.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.1 (Estimating A), bound b = O~(n^{a0} M) (p.37)

import Mathlib
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem root_sample_distance_sum {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (s k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ((Finset.univ.filter (fun u : Fin s → Fin n =>
        ¬ ∃ h : (Finset.univ.image u).Nonempty,
          ∑ v, (Finset.univ.image u).inf' h (fun x => d v x) ≤ 2 * k * DoublingMST.mstWeight d)).card : ℝ) ≤
      (n : ℝ) * ((n : ℝ) ^ s * Real.exp (-(k : ℝ) * s / n)) := by sorry

end MetricTSPSublinear
