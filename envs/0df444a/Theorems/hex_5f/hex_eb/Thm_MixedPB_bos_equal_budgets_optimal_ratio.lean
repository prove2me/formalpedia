-- Prove2me | Theorems.hex_5f.hex_eb.Thm_MixedPB_bos_equal_budgets_optimal_ratio
-- name    : MixedPB.bos_equal_budgets_optimal_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:02:21.639541+00:00
-- url     : https://prove2.me/theorems/5febf91f-f08c-5588-b31a-8209d49e9076
-- title:
--   BOS with equal budgets: the optimal ratio $\rho/\alpha$ in closed form
-- statement:
--   When all supporters of a project hold the same budget, the best ratio $\rho/\alpha$ that BOS can achieve for the project has a closed form.
--
--   Let $p$ be a project with $k=|N_p|\ge1$ supporters, each holding budget $\beta>0$, and put
--   $$
--   m=\min\Big(1,\ \frac{k\beta}{c(p)}\Big).
--   $$
--   Then
--   1. $p$ is $(\alpha,\rho)$-affordable with $\alpha=m$ and $\rho=1/k$: every supporter pays $\alpha\rho\,c(p)=m\,c(p)/k\le\beta$, and the payments total $\alpha\,c(p)$. The ratio of this certificate is $\rho/\alpha=\frac{1}{k\,m}$.
--   2. Every $(\alpha,\rho)$-affordability certificate of $p$ has
--   $$
--   \frac\rho\alpha\ \ge\ \frac1{k\,m}.
--   $$
--
--   So, with equal budgets, BOS ranks projects by $c(p)/\big(|N_p|\min(c(p),|N_p|\beta)\big)$. If the supporters can pay $c(p)$ in full ($k\beta\ge c(p)$), this is the MES price $\rho=1/k$ at $\alpha=1$. Otherwise BOS buys the fraction $\alpha=k\beta/c(p)$ of the cost with all of their money.
--
--   **Formalization Note** BOS affordability is `BOSAffordable` with constant budgets `fun _ => β`. The lower bound is `MixedPB.bos_ratio_lower_bound_by_supporter_money`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending, (alpha,rho)-affordability, after Papasotiropoulos et al. 2025).

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_equal_budgets_optimal_ratio {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (β : ℝ) (hβ : 0 < β) (p : P)
    (hk : 0 < (supporters I p).card) :
    BOSAffordable I (fun _ => β) p
        (min 1 ((supporters I p).card * β / I.cost p)) (1 / (supporters I p).card) ∧
    ∀ α ρ, BOSAffordable I (fun _ => β) p α ρ →
      1 / ((supporters I p).card * min 1 ((supporters I p).card * β / I.cost p)) ≤ ρ / α := by sorry

end MixedPB
