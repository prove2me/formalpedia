-- Prove2me | Theorems.hex_94.hex_cb.Thm_MixedPB_mes_budget_increase_eventually_selects_all
-- name    : MixedPB.mes_budget_increase_eventually_selects_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:57:03.535875+00:00
-- url     : https://prove2.me/theorems/94cb13d9-ae2c-5118-a2b5-bed9d0ca8f35
-- title:
--   MES with budget increase terminates: eventually every project is selected
-- statement:
--   **MES with budget increase is well defined**: after finitely many increase steps, MES selects every project.
--
--   Let $I$ be a participatory budgeting instance with budget $B$, let $P_0$ be the pre-selected projects, let $\alpha\ge0$ be the MES budget share and let $\beta>0$ be the budget increment. Let $\mu(p)>0$ be positive satisfaction values. Consider the ex-ante variant of Appendix D: after $x$ steps, the pre-allocation method is run with MES budget share
--
--   $$
--   \alpha_x=\alpha+\frac{x\beta}{B},
--   $$
--
--   giving payments $(\pi_i)$ and voter budgets $(b^x_i)$, and MES then runs from $P_0$ with these budgets. There is an $x_0\in\mathbb N$ such that for every $x\ge x_0$, every outcome $P^*$ of $\mathrm{MES}_M(x)$ (under any tie-breaking) satisfies
--
--   1. $P^*=P$, and consequently
--   2. $P^*$ is exhaustive at budget $B$, or $P^*$ is infeasible ($c(P^*)>B$).
--
--   The rule $\mathrm{MES}_{M+}$ returns the outcome at "the smallest $x^*\in\mathbb N$ for which either the outcome of $\mathrm{MES}_M(x^*)$ is exhaustive, or the outcome of $\mathrm{MES}_M(x^*+1)$ is infeasible". This result guarantees that a stopping step is reached after finitely many increases, so $x^*$, and with it $\mathrm{MES}_{M+}$, is well defined.
--
--   **Formalization Note** The ex-ante profile is `IsExAnteIncrease`. The bound holds for every pre-allocation method, since it only uses the rebalancing step.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix D (PDF p. 31): definition of MES_{M+} via the smallest x* with MES_M(x*) exhaustive or MES_M(x*+1) infeasible; Section 6.2 (PDF p. 13)

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

namespace MixedPB

theorem mes_budget_increase_eventually_selects_all {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (P₀ : Finset P)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 < β) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ π b, IsExAnteIncrease I P₀ α β x π b →
      ∀ Pstar, IsMESOutcome I μ P₀ b Pstar →
        Pstar = Finset.univ ∧
          (ExhaustiveAt I I.budget Pstar ∨ ¬ FeasibleAt I I.budget Pstar) := by sorry

end MixedPB
