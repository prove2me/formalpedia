-- Prove2me | Theorems.hex_98.hex_b2.Thm_BudgetWelfare_theorem_1_price_of_proportionality_n
-- name    : BudgetWelfare.theorem_1_price_of_proportionality_n
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:00.893061+00:00
-- url     : https://prove2.me/theorems/98b2f17a-23e3-52ba-9aa9-56df75c82d3c
-- title:
--   Theorem 1 — upper range respect and proportional spending give a welfare approximation of $\alpha^\star(n)$
-- statement:
--   **Theorem 1.** Any upper-range-respecting mechanism satisfying proportional spending attains a welfare approximation of $\alpha^\star(n) = \max_{\ell \in [n]} \frac{n\ell}{n + \ell(\ell-1)}$.
--
--   Stated profile by profile: for every $n \ge 1$, $m \ge 2$, profile $P \in \mathcal P_{n,m}$ and allocation $a \in \Delta(m-1)$ that satisfies upper range respect ($a_j \le \max_i p_{i,j}$) and proportional spending ($\sqcap(a,\mu^k) \ge \min(\frac{n-k+1}{n}, \sum_j \mu^k_j)$ for all $k \in [n]$) at $P$, every $b \in \Delta(m-1)$ has $w(b) \le \alpha^\star(n)\, w(a)$. Taking $a = A(P)$ gives the theorem for every such mechanism $A$.
--
--   Differences from the source:
--   - generalization: a mechanism A that is upper range respecting and satisfies proportional spending on every profile → an allocation a ∈ Δ(m−1) satisfying both conditions at the one profile P; reason: the proof uses only the two conditions at P (and Util's output at P); applied to a = A(P) for every P it gives the printed mechanism-level claim
--   - encoding: profiles, votes and mechanisms → `Profile n m` (votes in `stdSimplex ℝ (Fin m)`, 0-based `Fin` indices) and `Mechanism` with values in ℝ^m; reason: same objects; the simplex condition on mechanism outputs is `IsMechanism`, and every axiom quantifies over n ≥ 1, m ≥ 2
--   - encoding: the ratio w_Opt / w(A(P)) → cross-multiplied: w(b) compared with c · w(A(P)) for b ∈ Δ(m−1); reason: equivalent with the paper's reading w_Opt/0 = +∞; Lean's x/0 = 0 would make an upper bound vacuous
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Theorem 1, p. 13 (PDF p. 14); proof pp. 13–14 (PDF pp. 14–15)

import Mathlib
import Definitions.hex_43.hex_1b.Def_BudgetWelfare_AlphaBeta
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_36.hex_16.Def_BudgetWelfare_UpperRangeRespect
import Definitions.hex_a6.hex_3f.Def_BudgetWelfare_PropSpending

namespace BudgetWelfare

/-- **Theorem 1** (arXiv:2602.23027v2, p. 13, PDF p. 14; proof pp. 14–15): any
upper-range-respecting mechanism satisfying proportional spending attains a welfare approximation
of `α⋆(n) = max_{ℓ ∈ [n]} nℓ/(n + ℓ(ℓ−1))`.

Stated profile by profile: for every `n ≥ 1`, `m ≥ 2`, `P ∈ 𝒫_{n,m}` and every allocation
`a ∈ Δ(m−1)` that respects the upper range and satisfies proportional spending at `P`,
`w(b) ≤ α⋆(n) · w(a)` for every `b ∈ Δ(m−1)` (i.e. `w_Opt / w(a) ≤ α⋆(n)`). Applied to
`a = A(P)` this is the mechanism-level statement. -/
theorem theorem_1_price_of_proportionality_n (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (P : Profile n m) (a : Fin m → ℝ) (ha : a ∈ stdSimplex ℝ (Fin m))
    (hurr : UpperRangeRespectAt P a) (hps : PropSpendingAt P a) :
    ∀ b ∈ stdSimplex ℝ (Fin m), welfare P b ≤ alphaStar n * welfare P a := by sorry

end BudgetWelfare
