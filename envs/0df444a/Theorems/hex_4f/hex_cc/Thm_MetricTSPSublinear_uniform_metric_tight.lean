-- Prove2me | Theorems.hex_4f.hex_cc.Thm_MetricTSPSublinear_uniform_metric_tight
-- name    : MetricTSPSublinear.uniform_metric_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:21.376761+00:00
-- url     : https://prove2.me/theorems/4fcce585-2d93-5c9d-b3a6-029080b670db
-- title:
--   Uniform metric: $M=n-1$, $K=n/2$, so $nM=2(n-1)K$ (sharp Claim 3.2 is tight)
-- statement:
--   The uniform metric shows that the lower bound of **Claim 3.2** of Azarmehr–Behnezhad ($M/2\le K\le M$), in its sharpened form $K\ge\frac{n}{2(n-1)}M$ (platform theorem `MetricTSPSublinear.claim_3_2_sharp`), is tight. It is also the basic instance of the regime "$\mathrm{TSP}\approx M\Rightarrow K\approx M/2$" from the overview (Section 2.1).
--
--   **Setting.** For $n\ge2$, let $u$ be the uniform metric on $V=\{0,\dots,n-1\}$:
--   $$u(i,j)=\begin{cases}0,& i=j,\\ 1,& i\ne j.\end{cases}$$
--   Let $M$ be its MST weight and $K$ the optimal value of the Cut LP (P) of Section 2.1.1 on $V$.
--
--   **Claim.**
--
--   1. $u$ is a metric;
--   2. $M=n-1$;
--   3. $K=n/2$;
--   4. consequently $n\,M=2(n-1)\,K$, so the bound $nM\le2(n-1)K$ holds with equality.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Claim 3.2 (Section 3, p.9) and overview Section 2.1 (TSP ≈ M implies K ≈ M/2)

import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_6b.hex_14.Def_MetricTSPSublinear_cutLP

namespace MetricTSPSublinear

theorem uniform_metric_tight {n : ℕ} (hn : 2 ≤ n) :
    DoublingMST.IsMetric (fun i j : Fin n => if i = j then (0 : ℝ) else 1) ∧
    DoublingMST.mstWeight (fun i j : Fin n => if i = j then (0 : ℝ) else 1) = (n : ℝ) - 1 ∧
    cutLP (fun i j : Fin n => if i = j then (0 : ℝ) else 1) Finset.univ = (n : ℝ) / 2 ∧
    (n : ℝ) * DoublingMST.mstWeight (fun i j : Fin n => if i = j then (0 : ℝ) else 1) =
      2 * ((n : ℝ) - 1) * cutLP (fun i j : Fin n => if i = j then (0 : ℝ) else 1) Finset.univ := by
  sorry

end MetricTSPSublinear
