-- Prove2me | Theorems.hex_d1.hex_53.Thm_BudgetWelfare_corollary_1_utilProp_alphaStar
-- name    : BudgetWelfare.corollary_1_utilProp_alphaStar
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:25:09.783961+00:00
-- url     : https://prove2.me/theorems/d1536fa2-4452-5939-8804-8f1d2efd27e6
-- title:
--   Corollary 1 — UtilProp attains $\alpha^\star(n)$
-- statement:
--   **Corollary 1.** UtilProp attains a welfare approximation of $\alpha^\star(n)$: for every $n \ge 1$, $m \ge 2$ and $P \in \mathcal P_{n,m}$, every $b \in \Delta(m-1)$ has $w(b) \le \alpha^\star(n)\, w(\mathrm{UtilProp}(P))$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: the ratio w_Opt / w(A(P)) → cross-multiplied: w(b) compared with c · w(A(P)) for b ∈ Δ(m−1); reason: equivalent with the paper's reading w_Opt/0 = +∞; Lean's x/0 = 0 would make an upper bound vacuous
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Corollary 1, p. 15 (PDF p. 16)

import Mathlib
import Definitions.hex_8c.hex_cb.Def_BudgetWelfare_UtilProp
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Corollary 1** (arXiv:2602.23027v2, p. 15, PDF p. 16): UtilProp attains a welfare
approximation of `α⋆(n)`. -/
theorem corollary_1_utilProp_alphaStar : AttainsApprox utilProp (fun n _ => alphaStar n) := by sorry

end BudgetWelfare
