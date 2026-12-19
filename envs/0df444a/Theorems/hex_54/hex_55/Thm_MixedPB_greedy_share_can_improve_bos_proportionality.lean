-- Prove2me | Theorems.hex_54.hex_55.Thm_MixedPB_greedy_share_can_improve_bos_proportionality
-- name    : MixedPB.greedy_share_can_improve_bos_proportionality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:11:27.06241+00:00
-- url     : https://prove2.me/theorems/5455d672-3099-55f2-bef3-a09234f35fef
-- title:
--   A Greedy share can make BOS proportional
-- statement:
--   Giving half of the budget to Greedy can make [BOS](p2m:definition/67e20ec8-5a6f-5783-b8cf-bac283ac8c28) proportional on an instance where BOS alone is not. This is a formal counterpart of the experiments of Section 6.4, where BOS is mixed with Greedy and "slightly outperforms MES across both metrics for some greedy share".
--
--   There is a PB instance $I$ with $3$ voters, $2$ projects, and budget $B=6$ such that:
--
--   1. every outcome of BOS alone (equal initial budgets $B/n=2$, no pre-selected projects) violates EJR+ up to any project;
--   2. for all nonnegative initial BOS budgets $b$, for example those produced by the Value-Based pre-allocation method used in Section 6.4, the mixed rule $[\mathrm{Greedy},\mathrm{BOS}]([B/2,B])$ has an outcome;
--   3. for every choice of initial BOS budgets, every outcome of $[\mathrm{Greedy},\mathrm{BOS}]([B/2,B])$ satisfies EJR+ up to any project.
--
--   **The instance.** Project $p_0$ costs $5$ and is approved by voters $1,2$; project $p_1$ costs $2$ and is approved by voter $3$.
--
--   - BOS alone overspends on $p_0$ (at $(\alpha,\rho)=(4/5,1/2)$), so voter $3$ is left without $p_1$ ([bos_fails_ejr_plus_up_to_any_project](p2m:theorem/34bb0235-011a-5db6-a7b1-a7a32e5ca924)).
--   - With budget $3$, Greedy cannot afford $p_0$ and buys $p_1$. BOS then cannot fit $p_0$ ($2+5>6$), so the outcome is $\{p_1\}$. Here every group approving $p_0$ has at most two members, and $|N'|\cdot 2\le4<5$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' (Figure 6; BOS adapted with Value-Based pre-allocation and mixed with Greedy); Appendix E

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

open MixedPB

namespace MixedPB

theorem greedy_share_can_improve_bos_proportionality :
    ∃ (I : Instance 3 (Fin 2)), I.budget = 6 ∧
      (∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / 3) ∅ Q → ¬ EJRPlus I 1 Q) ∧
      (∀ b : Fin 3 → ℝ, (∀ i, 0 ≤ b i) →
        ∃ T Q, IsGreedyOutcome I .standard (I.budget / 2) ∅ T ∧ IsBOSOutcome I I.budget b T Q) ∧
      (∀ (b : Fin 3 → ℝ) (T Q : Finset (Fin 2)), IsGreedyOutcome I .standard (I.budget / 2) ∅ T →
        IsBOSOutcome I I.budget b T Q → EJRPlus I 1 Q) := by sorry

end MixedPB
