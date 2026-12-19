-- Prove2me | Theorems.hex_c5.hex_87.Thm_MixedPB_equal_split_eq_value_based_of_greedy_early_stopping
-- name    : MixedPB.equal_split_eq_value_based_of_greedy_early_stopping
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:01:37.065062+00:00
-- url     : https://prove2.me/theorems/c5871e9a-7607-55e2-aba8-b6b0cda0a05f
-- title:
--   Equal-Split = Value-Based when P₀ comes from Greedy with early stopping
-- statement:
--   This is the "interesting theoretical observation" of Section 6.3: **Equal-Split and Value-Based coincide when the pre-selected projects are chosen by Greedy with early stopping.**
--
--   Let $I$ be a participatory budgeting instance with cost satisfaction ($\mu=c$). Let $P_0$ be an outcome of $\mathrm{Greedy}$ with early stopping started from $\emptyset$ with any budget $B_{\mathrm G}$, under any tie-breaking. Let $v^*$ be the threshold value of $P_0$ under any MES budget $B_{\mathrm{MES}}$. Then for every voter $i$ the Value-Based payment equals the Equal-Split payment:
--
--   $$
--   \sum_{p\in P_0\cap A_i}\frac{c(p)}{\max\bigl(v(p),v^*\bigr)}
--   \;=\;
--   \sum_{p\in P_0\cap A_i}\frac{c(p)}{|N_p|}.
--   $$
--
--   Under cost satisfaction the value of a project is $v(p)=|N_p|$. Greedy with early stopping selects projects in order of decreasing support, so every selected project has at least as many supporters as every unselected one, and hence at least the threshold value $v^*$. In contrast, the standard Greedy rule may skip a highly supported but unaffordable project, and then the two methods can differ.
--
--   **Formalization Note** Greedy outcomes are the end points of `GreedyRun` with the `earlyStopping` variant. `IsThresholdValue` covers both the case of no eligible project ($v^*=0$) and the maximum eligible value.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 6.3 (PDF p. 15): 'the pre-allocation methods Equal-Split and Value-Based coincide when the set of pre-selected projects is chosen by Greedy with early stopping'

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB

theorem equal_split_eq_value_based_of_greedy_early_stopping {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G B_MES : ℝ) (P₀ : Finset P)
    (hgreedy : IsGreedyOutcome I .earlyStopping B_G ∅ P₀)
    (vstar : ℝ) (hv : IsThresholdValue I I.cost B_MES P₀ vstar) :
    valueBasedPayment I I.cost P₀ vstar = equalSplitPayment I P₀ := by sorry

end MixedPB
