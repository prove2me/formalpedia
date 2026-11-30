-- Prove2me | Theorems.hex_c1.hex_28.Thm_MinSumFPT_Gonz_surjectify_step
-- name    : MinSumFPT.Gonz.surjectify_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:19:55.323126+00:00
-- url     : https://prove2.me/theorems/c128bdd7-6cc1-49a5-87e6-25bf807deb27
-- title:
--   Moving a point into an empty cluster does not increase the min-sum cost
-- statement:
--   Let $d$ be a pseudometric on the points $\{0,\dots,n-1\}$ and let $\sigma$ be a labelling of the points by $k$ labels, with clusters $C_i=\sigma^{-1}(i)$ and min-sum cost $\mathrm{cost}(\sigma)=\sum_i\sum_{x,y\in C_i}d(x,y)$.
--
--   1. If the cluster $C_j$ is empty, then moving any single point $x$ into it does not increase the cost:
--   $$
--   \mathrm{cost}(\sigma[x \mapsto j]) \le \mathrm{cost}(\sigma).
--   $$
--   2. If $k \le n$ and $\sigma$ does not use every label, then some point $x$ lies in a cluster with at least two points.
--
--   Together these justify the final "surjectify" step of the algorithm: while some label is unused, move a point out of a cluster of size at least two into an empty cluster. Each move keeps all non-empty clusters non-empty, adds one new non-empty cluster, and never increases the cost, so the output uses exactly $k$ clusters when $k\le n$.
-- source:
--   Karthik C. S.–Lee–Rabani–Schwiegelshohn–Zhou, A Fixed Parameter Sublinear Time Approximation Scheme for Metric Min-Sum Clustering, arXiv:2610.15148, Theorem 1 (output is a partition into k clusters) and §1 p.1 (cost(C) = Σ_i Σ_{x,y∈C_i} d(x,y))

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost
import Definitions.hex_9d.hex_55.Def_MinSumFPT_wSum
import Definitions.hex_e3.hex_d9.Def_MinSumFPT_Gonz

namespace MinSumFPT.Gonz

theorem surjectify_step {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (σ : Fin n → Fin k) :
    (∀ (x : Fin n) (j : Fin k), clusterOf σ j = ∅ →
      labCost d (Function.update σ x j) ≤ labCost d σ) ∧
    (k ≤ n → ¬ Function.Surjective σ → ∃ x, 2 ≤ (clusterOf σ (σ x)).card) := by sorry

end MinSumFPT.Gonz
