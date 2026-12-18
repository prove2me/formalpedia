-- Prove2me | Theorems.hex_b3.hex_70.Thm_BudgetWelfare_corollary_2_greedyDecomp_alphaStar
-- name    : BudgetWelfare.corollary_2_greedyDecomp_alphaStar
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:05.880281+00:00
-- url     : https://prove2.me/theorems/b370f366-628d-5df3-932f-6826af050988
-- title:
--   Corollary 2 — GreedyDecomp attains $\alpha^\star(n)$
-- statement:
--   **Corollary 2.** GreedyDecomp attains a welfare approximation of $\alpha^\star(n)$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: the ratio w_Opt / w(A(P)) → cross-multiplied: w(b) compared with c · w(A(P)) for b ∈ Δ(m−1); reason: equivalent with the paper's reading w_Opt/0 = +∞; Lean's x/0 = 0 would make an upper bound vacuous
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Corollary 2, p. 16 (PDF p. 17)

import Mathlib
import Definitions.hex_2d.hex_3f.Def_BudgetWelfare_GreedyDecomp
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare

namespace BudgetWelfare

/-- **Corollary 2** (arXiv:2602.23027v2, p. 16, PDF p. 17): GreedyDecomp attains a welfare
approximation of `α⋆(n)`. -/
theorem corollary_2_greedyDecomp_alphaStar :
    AttainsApprox greedyDecomp (fun n _ => alphaStar n) := by sorry

end BudgetWelfare
