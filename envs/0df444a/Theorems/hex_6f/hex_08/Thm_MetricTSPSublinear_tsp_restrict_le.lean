-- Prove2me | Theorems.hex_6f.hex_08.Thm_MetricTSPSublinear_tsp_restrict_le
-- name    : MetricTSPSublinear.tsp_restrict_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:39:52.558272+00:00
-- url     : https://prove2.me/theorems/6f08328a-de7b-5971-bd8f-b0b38ff6b6f3
-- title:
--   Shortcutting: TSP of a sub-instance is at most TSP
-- statement:
--   Shortcutting: deleting points from a metric TSP instance cannot increase the optimal tour length. The sublinear estimators of Azarmehr–Behnezhad compare tour lengths on sampled or contracted point sets with the tour length on the whole input. This monotonicity is the basic fact behind such comparisons, and also behind the bound $\mathrm{TSP}\le M+K$ of **Claim 3.3**, where Euler tours are shortcut into Hamiltonian cycles.
--
--   **Setting.** Let $d$ be a metric on $V=\{0,\dots,n-1\}$. Let $m\ge1$ and let $\iota:\{0,\dots,m-1\}\to V$ be injective, so that it identifies an $m$-point subset $\iota(\{0,\dots,m-1\})\subseteq V$. Let $d_\iota(i,j)=d(\iota(i),\iota(j))$ be the induced metric on the sub-instance.
--
--   **Claim.**
--   $$\mathrm{TSP}(d_\iota)\;\le\;\mathrm{TSP}(d).$$
--
--   That is, the optimal tour on a subset of the points is no longer than the optimal tour on all of them.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.3 (Section 3, p.11; shortcutting step)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric

namespace MetricTSPSublinear

theorem tsp_restrict_le {n m : ℕ} (hm : 1 ≤ m) (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι : Fin m → Fin n) (hι : Function.Injective ι) :
    MetricTSP.tspOpt (fun i j => d (ι i) (ι j)) ≤ MetricTSP.tspOpt d := by
  sorry

end MetricTSPSublinear
