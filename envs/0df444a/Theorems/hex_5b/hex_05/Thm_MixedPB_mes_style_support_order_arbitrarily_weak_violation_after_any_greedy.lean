-- Prove2me | Theorems.hex_5b.hex_05.Thm_MixedPB_mes_style_support_order_arbitrarily_weak_violation_after_any_greedy
-- name    : MixedPB.mes_style_support_order_arbitrarily_weak_violation_after_any_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:13:01.764603+00:00
-- url     : https://prove2.me/theorems/5b059671-62ae-5276-a603-b71d07af695b
-- title:
--   Support-ordered MES-Style after any Greedy variant violates arbitrarily weak EJR and EJR+ up to $k$ projects
-- statement:
--   **MES-Style pre-allocation in support order (as in the source's experiments) can violate arbitrarily weak EJR and EJR+ up to $k$ projects, after either variant of Greedy.**
--
--   Fix any $k\in\mathbb N$, any $\theta>0$, and either variant of Greedy (standard, or with early stopping). Then there is an instance with the following properties.
--
--   1. Greedy, run from $\emptyset$ with budget $B_G\ge0$, selects $P_0$.
--   2. The remaining budget is $\alpha B=B-c(P_0)$.
--   3. The voters' payments $\pi$ come from MES-Style (Method 2) with initial budgets $B/n$, processing $P_0$ **in order of decreasing number of supporters** — the order used in the source's experiments ([definition](p2m:definition/109afc60-69fb-54af-a049-3e600f23ec6f)).
--   4. $b$ is the rebalanced pre-allocation profile (Definition 7), and $\alpha_M$ is the resulting minimum voter budget share (Definition 9).
--   5. $P^*$ is an outcome of MES with cost satisfaction, run from $P_0$ with budgets $b$.
--
--   In this instance the outcome $P^*$ violates both of the following:
--
--   - $\theta\alpha_M$-budget EJR up to $k$ projects (Definition 15);
--   - $\theta\alpha_M$-budget EJR+ up to $k$ projects (Definition 8).
--
--   This sharpens [the order-free version](p2m:theorem/fbc79d80-5527-509c-901f-18619e5c021f), whose MES-Style processing order was chosen adversarially. Here the order is the natural one, by decreasing support. So neither early stopping nor the support order gives MES-Style any proportionality guarantee relative to its own share $\alpha_M$, in contrast with Equal-Split.
--
--   **Formalization Note** The statement is the negation of the universal claim over all instances, Greedy outcomes, support-ordered MES-Style payments, rebalanced profiles, minimum shares, and MES outcomes. It asserts that the outcome satisfies `EJRk I (θ * αM) k Pstar ∨ EJRPlusK I (θ * αM) k Pstar`, and is stated with `B_MES = I.budget`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 7 (MES-Style violates alpha-budget EJR up to k projects after Greedy), Method 2 (MES-Style; experiments order P0 by number of supporters), Definitions 7-9, 15; Section 3.2 (early stopping).

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_10.hex_9a.Def_MixedPB_MESStyleSupportOrder
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem mes_style_support_order_arbitrarily_weak_violation_after_any_greedy (k : ℕ) (θ : ℝ) (hθ : 0 < θ) (v : GreedyVariant) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αM : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hbudget : I.budget = costSet I pre + α * I.budget)
      (hstyle : IsMESStyleSupportOrderPayment I I.budget pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αM)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRk I (θ * αM) k Pstar ∨ EJRPlusK I (θ * αM) k Pstar) := by sorry

end MixedPB
