-- Prove2me | Theorems.hex_49.hex_fc.Thm_MixedPB_mes_style_support_order_violates_arbitrarily_weak_alpha_ejr_after_any_greedy
-- name    : MixedPB.mes_style_support_order_violates_arbitrarily_weak_alpha_ejr_after_any_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:16:59.135495+00:00
-- url     : https://prove2.me/theorems/49fc3029-857f-5f93-b21f-f1bc5ebac98e
-- title:
--   Proposition 7 for both Greedy variants: support-ordered MES-Style violates $\theta\alpha$-EJR and EJR+ up to $k$ projects
-- statement:
--   **Proposition 7 for both Greedy variants and support-ordered MES-Style: MES-Style can violate $\theta\alpha$-budget EJR and EJR+ up to $k$ projects for every $\theta>0$.**
--
--   Fix any $k\in\mathbb N$, any $\theta>0$, and either variant of Greedy (standard, or with early stopping). Then there is an instance with the following properties.
--
--   1. Greedy, run from $\emptyset$ with budget $B_G\ge0$, selects $P_0$.
--   2. The available budget share is $\alpha$, with $B=c(P_0)+\alpha B$. In the instance, $\alpha=\tfrac12$.
--   3. The payments $\pi$ come from MES-Style (Method 2) with initial budgets $B/n$, processing $P_0$ by decreasing number of supporters ([definition](p2m:definition/109afc60-69fb-54af-a049-3e600f23ec6f)).
--   4. $b$ is the rebalanced pre-allocation profile (Definition 7).
--   5. $P^*$ is an outcome of MES with cost satisfaction, run from $P_0$ with budgets $b$.
--
--   In this instance the outcome $P^*$ violates both of the following:
--
--   - $\theta\alpha$-budget EJR up to $k$ projects (Definition 15);
--   - $\theta\alpha$-budget EJR+ up to $k$ projects (Definition 8).
--
--   Proposition 7 of the source shows that the outcome need not satisfy $\alpha$-budget EJR up to $k$ projects when Greedy breaks ties in favor of large projects. This theorem gives the same conclusion, with an arbitrary factor $\theta$, for both Greedy variants and any tie-breaking — in particular for Greedy with early stopping, which makes Equal-Split proportional (Theorem 3) — and with the support order of the source's experiments. It complements the statements relative to MES-Style's own minimum share $\alpha_M$ ([order-free](p2m:theorem/fbc79d80-5527-509c-901f-18619e5c021f), [support order](p2m:theorem/5b059671-62ae-5276-a603-b71d07af695b)).
--
--   **Formalization Note** The statement is the negation of the universal claim over all instances, Greedy outcomes, support-ordered MES-Style payments, available shares `α` with `I.budget = costSet I pre + α * I.budget`, rebalanced profiles, and MES outcomes. It asserts that the outcome satisfies `EJRk I (θ * α) k Pstar ∨ EJRPlusK I (θ * α) k Pstar`, and is stated with `B_MES = I.budget`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Proposition 7 (MES-Style violates alpha-budget EJR up to k projects after Greedy), Method 2 (MES-Style; experiments order P0 by number of supporters), Definitions 7-8, 15; Section 3.2 (early stopping).

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_10.hex_9a.Def_MixedPB_MESStyleSupportOrder

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem mes_style_support_order_violates_arbitrarily_weak_alpha_ejr_after_any_greedy (k : ℕ) (θ : ℝ) (hθ : 0 < θ) (v : GreedyVariant) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hbudget : I.budget = costSet I pre + α * I.budget)
      (hstyle : IsMESStyleSupportOrderPayment I I.budget pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRk I (θ * α) k Pstar ∨ EJRPlusK I (θ * α) k Pstar) := by sorry

end MixedPB
