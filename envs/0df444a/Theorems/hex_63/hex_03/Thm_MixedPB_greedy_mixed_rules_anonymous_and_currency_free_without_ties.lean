-- Prove2me | Theorems.hex_63.hex_03.Thm_MixedPB_greedy_mixed_rules_anonymous_and_currency_free_without_ties
-- name    : MixedPB.greedy_mixed_rules_anonymous_and_currency_free_without_ties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:54:22.199312+00:00
-- url     : https://prove2.me/theorems/6303eff2-c2e2-5012-a5ba-770008892c63
-- title:
--   Mixed rules of Greedy selectors are anonymous and currency-free when there are no ties
-- statement:
--   Let $\mathcal M=[R_1,\dots,R_m]$ be a mixed rule (Definition 4) whose stages are deterministic **Greedy selectors**. For each $j$ there is a Greedy variant (standard, or with early stopping) such that $R_j(J,B,S)$ is a Greedy outcome on every instance $J$, for every budget $B$ and start set $S$. Let $I$ be an instance in which the supporter counts $|N_p|$ are pairwise distinct. Fix budgets $[B_1,\dots,B_m]$ and sets $P_0,P^*$.
--
--   1. **Anonymity.** Let $I'$ arise from $I$ by renaming the voters with a permutation $\tau$, so that $A'_i=A_{\tau(i)}$ and $c'=c$. Then the execution of $\mathcal M$ on $I'$ leads from $P_0$ to $P^*$ if and only if the execution on $I$ does.
--   2. **Change of currency.** Let $I'$ arise from $I$ by a change of currency $s>0$, so that $A'_i=A_i$ and $c'=s\,c$. Then the execution of $\mathcal M$ on $I'$ with budgets $[sB_1,\dots,sB_m]$ leads from $P_0$ to $P^*$ if and only if the execution on $I$ with budgets $[B_1,\dots,B_m]$ does.
--
--   Together with the neutrality result for such mixed rules, this shows that a mixed rule built from Greedy stages satisfies all three standard symmetries on instances without support ties, whichever tie-breaking each selector implements.
--
--   **Formalization Note** Rules are functions `VotingRule n P`. The selector hypothesis is `∀ J B S, IsGreedyOutcome J v B S (R J B S)`. The proof combines `greedy_rules_anonymous`, `greedy_rules_invariant_under_change_of_currency`, `greedy_outcomes_unique_without_ties` and `mixed_run_transfer_of_componentwise_invariance`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 1 (voting rule), Definition 4 (mixed voting rule), Section 2 (Greedy).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

namespace MixedPB

theorem greedy_mixed_rules_anonymous_and_currency_free_without_ties {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hinj : Function.Injective fun p => (supporters I p).card)
    (rules : List (VotingRule n P))
    (hR : ∀ R ∈ rules, ∃ v : GreedyVariant, ∀ J B S, IsGreedyOutcome J v B S (R J B S))
    (budgets : List ℝ) (P₀ Pstar : Finset P) :
    (∀ (I' : Instance n P) (τ : Fin n ≃ Fin n),
      (∀ i, I'.approvals i = I.approvals (τ i)) → I'.cost = I.cost →
      (MixedRun I' rules budgets P₀ Pstar ↔ MixedRun I rules budgets P₀ Pstar)) ∧
    (∀ (I' : Instance n P) (s : ℝ), 0 < s → I'.approvals = I.approvals →
      (∀ p, I'.cost p = s * I.cost p) →
      (MixedRun I' rules (budgets.map fun B => s * B) P₀ Pstar ↔
        MixedRun I rules budgets P₀ Pstar)) := by sorry

end MixedPB
