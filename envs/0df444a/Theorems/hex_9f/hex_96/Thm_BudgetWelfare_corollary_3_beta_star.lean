-- Prove2me | Theorems.hex_9f.hex_96.Thm_BudgetWelfare_corollary_3_beta_star
-- name    : BudgetWelfare.corollary_3_beta_star
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:25:25.227312+00:00
-- url     : https://prove2.me/theorems/9f963ea0-73df-5e7d-ad64-71f4ede534bc
-- title:
--   Corollary 3 — UtilProp and GreedyDecomp attain $\beta^\star(m)$
-- statement:
--   **Corollary 3.** UtilProp and GreedyDecomp attain welfare approximations of $\beta^\star(m)$: for every $n \ge 1$, $m \ge 2$, $P$ and $b \in \Delta(m-1)$, $w(b) \le \beta^\star(m)\, w(\mathrm{UtilProp}(P))$ and $w(b) \le \beta^\star(m)\, w(\mathrm{GreedyDecomp}(P))$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: the ratio w_Opt / w(A(P)) → cross-multiplied: w(b) compared with c · w(A(P)) for b ∈ Δ(m−1); reason: equivalent with the paper's reading w_Opt/0 = +∞; Lean's x/0 = 0 would make an upper bound vacuous
--   - encoding: A^F: medians at a time of normalization (existence and uniqueness cited from Freeman et al. 2021) → `movingPhantom F`, medians at a normalization time chosen by `Classical.choose`; reason: same allocation by the cited existence and uniqueness
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Corollary 3, p. 16 (PDF p. 17)

import Mathlib
import Definitions.hex_8c.hex_cb.Def_BudgetWelfare_UtilProp
import Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Corollary 3** (arXiv:2602.23027v2, p. 16, PDF p. 17): UtilProp and GreedyDecomp attain
welfare approximations of `β⋆(m)`. -/
theorem corollary_3_beta_star :
    AttainsApprox utilProp (fun _ m => betaStar m) ∧
      AttainsApprox greedyDecomp (fun _ m => betaStar m) := by sorry

end BudgetWelfare
