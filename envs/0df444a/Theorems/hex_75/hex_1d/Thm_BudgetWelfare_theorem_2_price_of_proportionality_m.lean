-- Prove2me | Theorems.hex_75.hex_1d.Thm_BudgetWelfare_theorem_2_price_of_proportionality_m
-- name    : BudgetWelfare.theorem_2_price_of_proportionality_m
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:30.497503+00:00
-- url     : https://prove2.me/theorems/751d3c3c-d798-5baf-acab-c4c7d5de2819
-- title:
--   Theorem 2 — proportional spending and proportional upper bounds give a welfare approximation of $\beta^\star(m)$
-- statement:
--   **Theorem 2.** Any mechanism satisfying proportional spending and proportional upper bounds attains a welfare approximation of $\beta^\star(m) = \frac{\sqrt m + 1}{2}$.
--
--   Stated profile by profile: for every $n \ge 1$, $m \ge 2$, profile $P \in \mathcal P_{n,m}$ and allocation $a \in \Delta(m-1)$ satisfying proportional spending and proportional upper bounds ($a_j \le |\{i : p_{i,j} \ge a_j\}|/n$) at $P$, every $b \in \Delta(m-1)$ has $w(b) \le \beta^\star(m)\, w(a)$. Taking $a = A(P)$ gives the theorem for every such mechanism.
--
--   Differences from the source:
--   - generalization: a mechanism satisfying proportional spending and proportional upper bounds on every profile → an allocation a ∈ Δ(m−1) satisfying both conditions at the one profile P; reason: the proof uses only the two conditions at P (and Util's output at P); applied to a = A(P) for every P it gives the printed claim
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: the ratio w_Opt / w(A(P)) → cross-multiplied: w(b) compared with c · w(A(P)) for b ∈ Δ(m−1); reason: equivalent with the paper's reading w_Opt/0 = +∞; Lean's x/0 = 0 would make an upper bound vacuous
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Theorem 2, p. 16 (PDF p. 17); proof Appendix A.2, pp. 27–28 (PDF pp. 28–29)

import Mathlib
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_a6.hex_3f.Def_BudgetWelfare_PropSpending
import Definitions.hex_38.hex_cc.Def_BudgetWelfare_PropUpperBounds

namespace BudgetWelfare

/-- **Theorem 2** (arXiv:2602.23027v2, p. 16, PDF p. 17; proof Appendix A.2, pp. 27–28): any
mechanism satisfying proportional spending and proportional upper bounds attains a welfare
approximation of `β⋆(m) = (√m + 1)/2`.

Stated profile by profile: for every `n ≥ 1`, `m ≥ 2`, `P ∈ 𝒫_{n,m}` and every allocation
`a ∈ Δ(m−1)` satisfying proportional spending and proportional upper bounds at `P`,
`w(b) ≤ β⋆(m) · w(a)` for every `b ∈ Δ(m−1)`. Applied to `a = A(P)` this is the mechanism-level
statement. -/
theorem theorem_2_price_of_proportionality_m (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (a : Fin m → ℝ) (ha : a ∈ stdSimplex ℝ (Fin m))
    (hps : PropSpendingAt P a) (hpub : PropUpperBoundsAt P a) :
    ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ betaStar m * welfare P a := by sorry

end BudgetWelfare
