-- Prove2me | Theorems.hex_90.hex_fa.Thm_MixedPB_bos_unit_cost_equal_budgets_selects_max_support
-- name    : MixedPB.bos_unit_cost_equal_budgets_selects_max_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:53.817281+00:00
-- url     : https://prove2.me/theorems/90fae893-3872-506a-aff0-ba71dbf22b74
-- title:
--   BOS with unit costs and equal budgets selects a maximum-support project
-- statement:
--   In a multiwinner setting (all costs $1$) where all voters hold the same budget $\beta>0$, BOS always selects a fitting project with the maximum number of supporters. This holds whether or not that project can be fully funded, so on such a step BOS behaves like approval voting.
--
--   Let $S$ be the current selected set, and suppose BOS selects a project $p$ with parameters $(\alpha,\rho)$ whose ratio $\rho/\alpha$ is minimal among all fitting projects and all their affordability parameters (Appendix E). Then every project $q$ that fits into the remaining budget ($q\notin S$, $c(S)+1\le B$) satisfies
--   $$
--   |N_q|\le|N_p|.
--   $$
--
--   The reason is that the best ratio of a project with $k$ supporters is exactly
--   $$
--   \frac1{k\cdot\min(1,k\beta)},
--   $$
--   which is strictly decreasing in $k$. It is attained with $\alpha=\min(1,k\beta)$ and each supporter paying $\alpha/k$, and the money lower bound shows that it cannot be beaten. Starting from the equal budgets $B/n$, the first BOS selection in a multiwinner election is therefore always an approval winner. Unequal budgets, such as those produced by pre-allocation in the mixed framework, are needed for BOS to deviate from approval voting at a step.
--
--   **Formalization Note** The step is described by the hypotheses of the `step` constructor of `BOSRun`, with constant budgets `fun _ => β` and unit costs. The proof uses `MixedPB.bos_ratio_lower_bound_by_supporter_money`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending, after Papasotiropoulos et al. 2025) and Section 7.1 (Multiwinner Voting: unit costs).

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_unit_cost_equal_budgets_selects_max_support {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (β : ℝ) (hβ : 0 < β)
    (hunit : ∀ r, I.cost r = 1) (p : P) (α ρ : ℝ)
    (hbos : BOSAffordable I (fun _ => β) p α ρ)
    (hmin : ∀ r α' ρ', AffordableAt I B S r → BOSAffordable I (fun _ => β) r α' ρ' →
      ρ / α ≤ ρ' / α') :
    ∀ q, AffordableAt I B S q → (supporters I q).card ≤ (supporters I p).card := by sorry

end MixedPB
