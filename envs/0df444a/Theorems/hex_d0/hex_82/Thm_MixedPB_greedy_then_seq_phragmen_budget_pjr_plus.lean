-- Prove2me | Theorems.hex_d0.hex_82.Thm_MixedPB_greedy_then_seq_phragmen_budget_pjr_plus
-- name    : MixedPB.greedy_then_seq_phragmen_budget_pjr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:49:24.357481+00:00
-- url     : https://prove2.me/theorems/d0826b1a-1bbf-5375-bd35-a7d5331dad12
-- title:
--   Greedy + Seq-Phragmén satisfies $(1-\alpha_G)$-budget PJR+
-- statement:
--   The mixed rule *Greedy followed by Sequential Phragmén*, as set up in Section 6.4 of the paper, satisfies $(1-\alpha_G)$-budget PJR+ up to any project.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$ ($|N|=n$), approval sets $A_i$, positive costs $c$, and budget $B$. Fix a greedy share $\alpha_G\ge0$ and either Greedy variant (standard or early stopping).
--
--   1. Let $P_0$ be any outcome of Greedy with budget $\alpha_G B$, started from the empty set.
--   2. Let $Q$ be any outcome of the adapted Sequential Phragmén rule with total budget $B$, started from $P_0$ and the Equal-Split loads $\pi_i=\sum_{p\in P_0\cap A_i}c(p)/|N_p|$.
--
--   Then for every nonempty group $N'\subseteq N$ and every project $p\notin Q$ approved by all members of $N'$,
--
--   $$
--   \frac{(1-\alpha_G)\,|N'|\,B}{n}\;<\;c\Big(\big\{q\in Q:q\in A_i\text{ for some }i\in N'\big\}\Big)+c(p).
--   $$
--
--   In words, the mixed rule guarantees every group proportional representation, in the PJR+ sense, with respect to the budget share $1-\alpha_G$ not given to Greedy. This parallels the paper's guarantees for Greedy mixed with MES. Proposition 1 shows that no rule can do better than its available budget share.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 (mixing Greedy with SeqPhragmen, Equal-Split initial budgets) and Appendix E; alpha-budget notion of Definition (alpha-budget) in Section 4; PJR+ as in Brill & Peters (EC 2023)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_then_seq_phragmen_budget_pjr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (αG : ℝ) (hαG : 0 ≤ αG) (P₀ Q : Finset P)
    (hG : IsGreedyOutcome I v (αG * I.budget) ∅ P₀)
    (hQ : IsSeqPhragmenOutcome I I.budget (equalSplitPayment I P₀) P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      (1 - αG) * (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p := by sorry

end MixedPB
