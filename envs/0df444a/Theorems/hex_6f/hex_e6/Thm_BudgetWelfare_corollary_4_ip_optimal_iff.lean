-- Prove2me | Theorems.hex_6f.hex_e6.Thm_BudgetWelfare_corollary_4_ip_optimal_iff
-- name    : BudgetWelfare.corollary_4_ip_optimal_iff
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:37.782063+00:00
-- url     : https://prove2.me/theorems/6fe6a709-bcb9-5e8d-b82e-2d1fc7e4a94b
-- title:
--   Corollary 4 — welfare-optimal decomposable allocations are the $c$-marginals of optimal solutions of $\mathrm{IP}(P)$
-- statement:
--   **Corollary 4.** For any $P \in \mathcal P_{n,m}$, an allocation $a^\star \in \Delta(m-1)$ is a welfare-optimal decomposable allocation if and only if there is an optimal solution $(x^\star, c^\star, u^\star)$ of $\mathrm{IP}(P)$ with $a^\star_j = \sum_{i \in [n]} c^\star_{i,j}$ for every $j \in [m]$.
--
--   Differences from the source:
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Corollary 4, p. 41 (PDF p. 42)

import Mathlib
import Definitions.hex_48.hex_2b.Def_BudgetWelfare_IntegerProgram
import Definitions.hex_d0.hex_22.Def_BudgetWelfare_UtilDecomp

namespace BudgetWelfare

/-- **Corollary 4** (arXiv:2602.23027v2, p. 41, PDF p. 42): for any `P ∈ 𝒫_{n,m}`,
`a⋆ ∈ Δ(m−1)` is a welfare-optimal decomposable allocation if and only if there exists an optimal
solution `(x⋆, c⋆, u⋆)` of `IP(P)` with `a⋆_j = Σ_{i ∈ [n]} c⋆_{i,j}` for every `j ∈ [m]`. -/
theorem corollary_4_ip_optimal_iff (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m)
    (a : Fin m → ℝ) (ha : a ∈ stdSimplex ℝ (Fin m)) :
    IsWelfareOptDecomposable P a ↔
      ∃ x c u : Fin n → Fin m → ℝ, IPOptimal P x c u ∧ ∀ j, a j = ∑ i, c i j := by sorry

end BudgetWelfare
