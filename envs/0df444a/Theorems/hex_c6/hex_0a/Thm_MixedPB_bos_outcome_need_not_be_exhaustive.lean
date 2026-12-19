-- Prove2me | Theorems.hex_c6.hex_0a.Thm_MixedPB_bos_outcome_need_not_be_exhaustive
-- name    : MixedPB.bos_outcome_need_not_be_exhaustive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:49:06.928329+00:00
-- url     : https://prove2.me/theorems/c60abc37-0ceb-5f19-bf04-9eb334326090
-- title:
--   BOS outcomes need not be exhaustive
-- statement:
--   The Method of Equal Shares with Bounded Overspending (BOS) need not produce an exhaustive outcome, even with the standard voter budgets $B/n$ and no pre-selected projects.
--
--   There is a participatory-budgeting instance with total budget $B$ for which BOS has at least one outcome when it starts from $P_0=\emptyset$ and voter budgets $b_i=B/n$. Moreover, **every** such BOS outcome $P^*$ is non-exhaustive: some project $q\notin P^*$ satisfies
--
--   $$
--   c(P^*)+c(q)\le B.
--   $$
--
--   A witness has $n=3$ voters, $B=3$, and two projects:
--
--   1. $p_0$, with $c(p_0)=2$, approved by voters $1$ and $3$;
--   2. $p_1$, with $c(p_1)=1$, approved by voter $3$.
--
--   Each voter starts with budget $1$. Under BOS, $p_0$ attains the smallest ratio $\rho/\alpha=1/2$ (with $\alpha=1$ and $\rho=1/2$). Buying it charges each of its supporters $\rho\cdot c(p_0)=1$, which leaves voter $3$ with budget $0$. Project $p_1$ still fits into the remaining budget $1$, but its only supporter has no budget left, so BOS stops at $\{p_0\}$.
--
--   This is why Appendix E describes BOS as producing only an *almost* exhaustive outcome. It also explains why, in the mixed-rules framework, BOS is combined with an exhaustive completion such as Greedy.
--
--   **Formalization Note** BOS outcomes are given by `IsBOSOutcome` from the definition module `Def_MixedPB_BOS`, which allows arbitrary tie-breaking. The claim is stated for every outcome, so it does not depend on tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending paragraph: 'produces an almost exhaustive outcome'; 'BOS terminates when ... there are no voters with positive budget who support an unselected project')

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_outcome_need_not_be_exhaustive :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q →
        ¬ ExhaustiveAt I I.budget Q := by sorry

end MixedPB
