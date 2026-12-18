-- Prove2me | Theorems.hex_7e.hex_e4.Thm_BudgetWelfare_lemma_2_utilProp_prop_spending
-- name    : BudgetWelfare.lemma_2_utilProp_prop_spending
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:24:17.607486+00:00
-- url     : https://prove2.me/theorems/7ee4991a-351d-58da-9f58-d016645f992d
-- title:
--   Lemma 2 — UtilProp satisfies proportional spending
-- statement:
--   **Lemma 2.** UtilProp satisfies proportional spending: for every profile ($n \ge 1$, $m \ge 2$) and $k \in [n]$, $\sqcap(\mathrm{UtilProp}(P), \mu^k) \ge \min(\frac{n-k+1}{n}, \sum_j \mu^k_j)$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Lemma 2, p. 15 (PDF p. 16)

import Mathlib
import Definitions.hex_8c.hex_cb.Def_BudgetWelfare_UtilProp
import Definitions.hex_a6.hex_3f.Def_BudgetWelfare_PropSpending

namespace BudgetWelfare

/-- **Lemma 2** (arXiv:2602.23027v2, p. 15, PDF p. 16): UtilProp satisfies proportional
spending. -/
theorem lemma_2_utilProp_prop_spending : PropSpending utilProp := by sorry

end BudgetWelfare
