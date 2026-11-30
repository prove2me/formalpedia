-- Prove2me | Theorems.hex_6f.hex_6f.Thm_MetricTSPSublinear_tsp_additive_perturb
-- name    : MetricTSPSublinear.tsp_additive_perturb
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:12:54.504291+00:00
-- url     : https://prove2.me/theorems/6f6f1eb1-d20d-54a1-80e0-5616a7f8af0b
-- title:
--   Additive stability: $|\mathrm{TSP}_d-\mathrm{TSP}_{d'}|\le n\varepsilon$
-- statement:
--   Additive stability of the optimal tour. If every distance is known only up to an additive error $\varepsilon$ (for example, after rounding distances to a grid, as in the implementation of the estimators of Azarmehr–Behnezhad, Section 9), the optimal tour length changes by at most $n\varepsilon$. This is the additive companion of the multiplicative estimate `tsp_metric_compare`.
--
--   **Setting.** Let $d,d'$ be nonnegative cost functions on $V=\{0,\dots,n-1\}$ with
--   $$|d(u,v)-d'(u,v)|\le\varepsilon\qquad\text{for all }u,v .$$
--   Write $\mathrm{TSP}_d$ for the minimum over cyclic orderings $\pi$ of $\sum_i d(\pi(i),\pi(i+1))$.
--
--   **Claim.**
--   $$\bigl|\mathrm{TSP}_d-\mathrm{TSP}_{d'}\bigr|\;\le\;n\,\varepsilon .$$
--
--   **Formalization Note.** Nonnegativity is assumed only so that the infimum defining $\mathrm{TSP}$ is bounded below; no triangle inequality is needed.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9 (approximate/rounded distances)

import Definitions.hex_fa.hex_29.Def_MetricTSP_model

namespace MetricTSPSublinear

theorem tsp_additive_perturb {n : ℕ} (d d' : Fin n → Fin n → ℝ) (hd0 : ∀ u v, 0 ≤ d u v)
    (hd0' : ∀ u v, 0 ≤ d' u v) (ε : ℝ) (hε : ∀ u v, |d u v - d' u v| ≤ ε) :
    |MetricTSP.tspOpt d - MetricTSP.tspOpt d'| ≤ n * ε := by
  sorry

end MetricTSPSublinear
