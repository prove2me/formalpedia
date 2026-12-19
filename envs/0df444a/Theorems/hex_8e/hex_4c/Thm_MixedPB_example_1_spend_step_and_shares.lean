-- Prove2me | Theorems.hex_8e.hex_4c.Thm_MixedPB_example_1_spend_step_and_shares
-- name    : MixedPB.example_1_spend_step_and_shares
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:16:00.492992+00:00
-- url     : https://prove2.me/theorems/8e4c0b90-59ed-5317-8b62-3c753eba1a3b
-- title:
--   Example 1: available shares $0.5,0.5,0.15$ and Spend picks $\{p_5,p_6\}$
-- statement:
--   **Example 1: the available budget shares and the Spend step.**
--
--   Consider the instance of Example 1 (Section 2): budget $B=100$, five voters, and six projects $p_1,\dots,p_6$ with costs
--
--   $$
--   c(p_1)=28,\ c(p_2)=12,\ c(p_3)=45,\ c(p_4)=12,\ c(p_5)=8,\ c(p_6)=6 .
--   $$
--
--   The mixed rule $[\mathrm{MES},\mathrm{Greedy},\mathrm{Spend}]$ is run with rule budgets $[50,90,100]$. Given the intermediate outcomes $P_1=\{p_1,p_2\}$ and $P_2=\{p_1,p_2,p_3\}$ reported in the example:
--
--   1. MES has available budget share $(50-c(\emptyset))/100=0.5$;
--   2. Greedy has available budget share $(90-c(P_1))/100=0.5$;
--   3. Spend has available budget share $(100-c(P_2))/100=0.15$;
--   4. the outcome of Spend, a superset of $P_2$ of cost at most $100$ with maximum total cost, is exactly $P_2\cup\{p_5,p_6\}$.
--
--   These are the steps (1)–(3) of Example 1, including the final outcome $P_3=P_2\cup\{p_5,p_6\}$ of the mixed rule.
--
--   **Formalization Note** Projects $p_1,\dots,p_6$ are `Fin 6` elements $0,\dots,5$. The approval profile is not needed for these claims, so the instance is fixed only through its budget and costs. Spend's choice is characterized by maximality among feasible supersets of $P_2$.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 2, Example 1, PDF p. 5: steps (1)-(3) (alpha_MES = 0.5, alpha_Greedy = 0.5, alpha_Spend = 0.15, Spend(100, P2) selects P3 = P2 u {p5, p6}).

import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

namespace MixedPB

theorem example_1_spend_step_and_shares (I : Instance 5 (Fin 6)) (hB : I.budget = 100)
    (hc : I.cost = ![28, 12, 45, 12, 8, 6]) :
    AvailableShare I 50 ∅ (1 / 2) ∧
    AvailableShare I 90 {0, 1} (1 / 2) ∧
    AvailableShare I 100 {0, 1, 2} (3 / 20) ∧
    ∀ Q : Finset (Fin 6), {0, 1, 2} ⊆ Q → costSet I Q ≤ 100 →
      (∀ Q' : Finset (Fin 6), {0, 1, 2} ⊆ Q' → costSet I Q' ≤ 100 → costSet I Q' ≤ costSet I Q) →
      Q = {0, 1, 2, 4, 5} := by sorry

end MixedPB
