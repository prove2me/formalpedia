-- Prove2me | Theorems.hex_a5.hex_d6.Thm_BudgetWelfare_proposition_11_ip_feasible_iff
-- name    : BudgetWelfare.proposition_11_ip_feasible_iff
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:58.678099+00:00
-- url     : https://prove2.me/theorems/a5d629d3-b53e-5fc2-876f-4441153e095e
-- title:
--   Proposition 11 — feasibility in $\mathrm{IP}(P)$ characterizes decomposable allocations with contributions $c$
-- statement:
--   **Proposition 11.** Let $P \in \mathcal P_{n,m}$ and $c \in [0,1]^{n\times m}$, and let $a_j = \sum_{i \in [n]} c_{i,j}$. Then $a$ is an allocation in $\Delta(m-1)$ that is decomposable with voter contributions $c$ if and only if there exist $x \in \{0,1\}^{n\times m}$ and $u \in [0,1]^{n\times m}$ such that $(x,c,u)$ is a feasible solution of $\mathrm{IP}(P)$.
--
--   Differences from the source:
--   - reading: "a ∈ Δ(m−1) defined as a_j = Σ_i c_{i,j} is a decomposable allocation with voter contributions c" → (a ∈ Δ(m−1) ∧ c certifies that a is decomposable) on the left of the iff; reason: the backward direction of the proof derives a ∈ Δ(m−1) from constraint (5), so membership is part of the claim, not a hypothesis
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Proposition 11, p. 41 (PDF p. 42)

import Mathlib
import Definitions.hex_48.hex_2b.Def_BudgetWelfare_IntegerProgram
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable

namespace BudgetWelfare

/-- **Proposition 11** (arXiv:2602.23027v2, p. 41, PDF p. 42): for a profile `P ∈ 𝒫_{n,m}` and
`c ∈ [0,1]^{n×m}`, the vector `a` with `a_j = Σ_{i ∈ [n]} c_{i,j}` is an allocation
`a ∈ Δ(m−1)` that is decomposable with voter contributions `c` if and only if there exist
`x ∈ {0,1}^{n×m}` and `u ∈ [0,1]^{n×m}` such that `(x, c, u)` is a feasible solution of
`IP(P)`. -/
theorem proposition_11_ip_feasible_iff (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m)
    (c : Fin n → Fin m → ℝ) (hc : ∀ i j, 0 ≤ c i j ∧ c i j ≤ 1) :
    ((fun j => ∑ i, c i j) ∈ stdSimplex ℝ (Fin m) ∧
        IsContribution P (fun j => ∑ i, c i j) c) ↔
      ∃ x u : Fin n → Fin m → ℝ, IPFeasible P x c u := by sorry

end BudgetWelfare
