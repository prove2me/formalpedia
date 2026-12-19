-- Prove2me | Theorems.hex_89.hex_ad.Thm_MixedPB_greedy_share_can_improve_seq_phragmen_proportionality
-- name    : MixedPB.greedy_share_can_improve_seq_phragmen_proportionality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:11:12.678189+00:00
-- url     : https://prove2.me/theorems/89ad5a4b-6b9d-5458-bede-bddbbe02f659
-- title:
--   A Greedy share can make Sequential Phragmén proportional
-- statement:
--   Giving part of the budget to the purely utilitarian Greedy rule can *increase* the proportionality of [Sequential Phragmén](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219). This is a formal instance of the surprising empirical effect reported in Section 6.4 ("for SeqPhragmén and GreedyCC, proportionality increases as we allocate more budget to a purely utilitarian rule").
--
--   There is a PB instance $I$ with $n=2$ voters and budget $B=8$ such that:
--
--   1. every outcome of Sequential Phragmén alone (zero initial loads, no pre-selected projects) violates EJR+ up to any project;
--   2. the mixed rule $[\mathrm{Greedy},\mathrm{SeqPhragmén}]([\tfrac34B,B])$ has an outcome. Here Greedy runs with budget $\tfrac34B=6$ and outputs $T$; then Sequential Phragmén completes $T$ with budget $B$, starting from the Equal-Split loads $\pi_i=\sum_{p\in A_i\cap T}c(p)/|N_p|$ (the adaptation used in Section 6.4);
--   3. every outcome of this mixed rule satisfies EJR+ up to any project.
--
--   **The instance.** Voter $1$ approves $a$ (cost $1$) and $c$ (cost $6$); voter $2$ approves $b$ (cost $2$) and $c$.
--
--   - Sequential Phragmén alone buys $a$ and $b$, after which $c$ no longer fits. The whole electorate is then underrepresented with respect to $c$.
--   - Greedy with budget $6$ buys the most popular project $c$. Sequential Phragmén, starting from loads $(3,3)$, then completes with $a$, which is earned at time $4$, before $b$ at time $5$. The outcome is $\{a,c\}$.
--   - In $\{a,c\}$, the only underrepresented group is voter $2$ alone with project $b$. Voter $2$ already has satisfaction $6$, and $6+2>4=\tfrac{1\cdot8}{2}$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' (Figure 6; 'It is surprising that for SeqPhragmen and GreedyCC, proportionality increases as we allocate more budget to a purely utilitarian rule'; SeqPhragmen adapted via Equal-Split initial loads)

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

open MixedPB

namespace MixedPB

theorem greedy_share_can_improve_seq_phragmen_proportionality :
    ∃ (I : Instance 2 (Fin 3)), I.budget = 8 ∧
      (∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → ¬ EJRPlus I 1 Q) ∧
      (∃ T Q, IsGreedyOutcome I .standard (3 / 4 * I.budget) ∅ T ∧
        IsSeqPhragmenOutcome I I.budget (equalSplitPayment I T) T Q) ∧
      (∀ T Q, IsGreedyOutcome I .standard (3 / 4 * I.budget) ∅ T →
        IsSeqPhragmenOutcome I I.budget (equalSplitPayment I T) T Q → EJRPlus I 1 Q) := by sorry

end MixedPB
