-- Prove2me | Theorems.hex_4c.hex_40.Thm_CarbonPricingTraffic_corollary_3_1_budget_interval
-- name    : CarbonPricingTraffic.corollary_3_1_budget_interval
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:57:03.771366+00:00
-- url     : https://prove2.me/theorems/4c40fa5e-f2de-5543-be28-eae0584c4a73
-- title:
--   Corollary 3.1 (proof): feasible budgets form $[B_{\min},\infty)$ and $\lambda=1$ separates
-- statement:
--   Consider a network instance with feasible flows $\mathcal F$ and a single externality class ($|J|=1$) with constant factors $g_{i,p}\ge0$, so that $G(x)=\sum_{(i,p)}g_{i,p}\,x_{i,p}$. Then there is a number $B_{\min}$ such that:
--
--   1. $B_{\min}=\min_{x\in\mathcal F}G(x)$ is attained and $B_{\min}\ge0$;
--   2. the set of feasible budgets $\{B\in\mathbb R_{\ge0}\mid\exists x\in\mathcal F:G(x)\le B\}$ is exactly the interval $[B_{\min},\infty)$;
--   3. the vector $\lambda=1$ strictly separates $B_{\min}$ from every other feasible budget:
--   $$
--   1\cdot B_{\min}<1\cdot B'\qquad\text{for every feasible }B'\ne B_{\min}.
--   $$
--
--   This is the first step of the proof of Corollary 3.1: "As the set of feasible budgets is an interval, we may instantiate the separating vector in this proof with $\lambda:=1$." It applies the proof of Theorem 3.3 to the minimal feasible budget.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Corollary 3.1, p. 13

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **The feasible budgets form an interval, in the proof of Corollary 3.1** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 13: "As the
set of feasible budgets is an interval, we may instantiate the separating vector in this proof with
`λ := 1`"). For a single externality class with constant factors `g_{i,p} ≥ 0`, the minimum
feasible budget `B_min = min_{x ∈ F} G(x)` exists, `B_min ≥ 0`, the set of feasible budgets is the
interval `[B_min, ∞)`, and `λ = 1` strictly separates `B_min` from every other feasible budget:
`1 · B_min < 1 · B'` for every feasible `B' ≠ B_min`. -/
theorem corollary_3_1_budget_interval (N : Inst) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    ∃ Bmin : ℝ, 0 ≤ Bmin ∧ (∃ x ∈ N.feasible, N.G1 g0 x = Bmin) ∧
      {B : ℝ | N.BudgetFeasible (N.single g0) (fun _ => B)} = Set.Ici Bmin ∧
      ∀ B' : ℝ, N.BudgetFeasible (N.single g0) (fun _ => B') → B' ≠ Bmin → 1 * Bmin < 1 * B' := by sorry

end CarbonPricingTraffic
