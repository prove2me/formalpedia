-- Prove2me | Theorems.hex_86.hex_9f.Thm_MixedPB_example_1_mes_and_greedy_steps
-- name    : MixedPB.example_1_mes_and_greedy_steps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:43:41.617136+00:00
-- url     : https://prove2.me/theorems/869f123a-97c1-5ab2-84e6-e6c07c5e26f6
-- title:
--   Example 1: the MES and Greedy steps
-- statement:
--   **Example 1, steps (1) and (2)**: the MES and Greedy stages of the mixed rule $\mathcal R=[\mathrm{MES},\mathrm{Greedy},\mathrm{Spend}]$ with rule budgets $[50,90,100]$.
--
--   The instance has budget $B=100$, five voters and six projects $p_1,\dots,p_6$, with
--
--   | | $p_1$ | $p_2$ | $p_3$ | $p_4$ | $p_5$ | $p_6$ |
--   |---|---|---|---|---|---|---|
--   | cost | 28 | 12 | 45 | 12 | 8 | 6 |
--
--   and approval sets
--
--   $$
--   A_1=\{p_1,p_4,p_6\},\ A_2=\{p_1,p_3,p_4\},\ A_3=\{p_1,p_3,p_4,p_5\},\ A_4=\{p_1,p_2,p_3,p_5\},\ A_5=\{p_2,p_3\}.
--   $$
--
--   Then:
--
--   1. $\mathrm{MES}(50,\emptyset)$, which gives every voter $50/5=10$ and uses cost satisfaction, has a terminal run that selects $P_1=\{p_1,p_2\}$ and leaves the voter budgets $(3,3,3,0,1)$. It buys $p_1$ at price $\rho=1/4$, each of its four supporters paying $7$, and then $p_2$ at $\rho=3/4$, with voter 4 paying 3 and voter 5 paying 9. Afterwards no project can be afforded by its supporters.
--   2. $\mathrm{Greedy}(90,P_1)$ selects $p_3$, the most approved affordable project, and terminates with $P_2=\{p_1,p_2,p_3\}$. This is the only outcome of standard Greedy here: the remaining budget $90-85=5$ affords none of $p_4,p_5,p_6$.
--
--   Together with [the Spend step and the available budget shares](p2m:theorem/8e4c0b90-59ed-5317-8b62-3c753eba1a3b), this verifies the whole computation of Example 1.
--
--   **Formalization Note** Projects $p_1,\dots,p_6$ are `0,…,5 : Fin 6` and voters $1,\dots,5$ are `0,…,4 : Fin 5`. The approval table is taken from the paper's LaTeX source (arXiv 2606.23320v2).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Example 1 (PDF p. 5), steps (1) and (2); approval table from the arXiv LaTeX source 2606.23320v2

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

theorem example_1_mes_and_greedy_steps (I : Instance 5 (Fin 6)) (hB : I.budget = 100)
    (hc : I.cost = ![28, 12, 45, 12, 8, 6])
    (hA : I.approvals = ![{0, 3, 5}, {0, 2, 3}, {0, 2, 3, 4}, {0, 1, 2, 4}, {1, 2}]) :
    (∃ s : MESState 5 (Fin 6), MESRun I I.cost ⟨∅, fun _ => I.budget / 2 / 5⟩ s ∧
      MESTerminal I s ∧ s.chosen = {0, 1} ∧ s.remaining = ![3, 3, 3, 0, 1]) ∧
    IsGreedyOutcome I .standard 90 {0, 1} {0, 1, 2} ∧
    (∀ T, IsGreedyOutcome I .standard 90 {0, 1} T → T = {0, 1, 2}) := by sorry

end MixedPB
