-- Prove2me | Theorems.hex_ad.hex_1f.Thm_MetricTSPSublinear_closed_walk_lower_bound
-- name    : MetricTSPSublinear.closed_walk_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:34:03.365132+00:00
-- url     : https://prove2.me/theorems/ad1fe14a-67a5-5b16-b4b4-893564730e07
-- title:
--   Eq. (2) lower half for closed walks: $\max(M,2K)\le$ length of any spanning closed walk
-- statement:
--   The lower half of inequality **(2)** of Azarmehr–Behnezhad, $\max(M,2K)\le\mathrm{TSP}$ (Section 2.1.1, proved in Claim 3.3), extended from Hamiltonian cycles to arbitrary closed walks.
--
--   The paper argues: "a Hamiltonian cycle traverses any cut at least twice. Therefore, setting $x_e=\frac12$ on the cycle yields a feasible solution of (P), and $K\le\frac12\mathrm{TSP}$. Also, removing any edge from the Hamiltonian cycle yields a spanning tree (which is a path). Therefore, $\mathrm{TSP}\ge M$."
--
--   **Setting.**
--
--   1. $d$ is a metric on $V=\{0,\dots,n-1\}$, with minimum spanning tree weight $M$ and Cut LP value $K$.
--   2. $v_0,\dots,v_{k-1}$ (indices mod $k$) is a closed walk visiting every vertex of $V$, possibly repeating vertices.
--
--   **Claim.**
--   $$\max(M,\,2K)\le\sum_{i=0}^{k-1}d(v_i,v_{i+1}) .$$
--
--   In particular this holds for every Hamiltonian cycle, giving $\max(M,2K)\le\mathrm{TSP}$. The bound $M\le$ (walk length) follows from $M\le2K$ (Claim 3.2), so no spanning-tree extraction from the walk is needed.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, inequality (2) max(M,2K) <= TSP (p.3) and proof of Claim 3.3 lower bound (p.11); extended to closed walks

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight

namespace MetricTSPSublinear

theorem closed_walk_lower_bound {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (k : ℕ) (f : Fin k → Fin n) (hf : Function.Surjective f) :
    max (DoublingMST.mstWeight d) (2 * cutLP d Finset.univ) ≤ ∑ i, d (f i) (f (finRotate k i)) := by
  sorry

end MetricTSPSublinear
