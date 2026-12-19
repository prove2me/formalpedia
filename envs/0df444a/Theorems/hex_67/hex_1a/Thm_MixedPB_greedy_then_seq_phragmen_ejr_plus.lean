-- Prove2me | Theorems.hex_67.hex_1a.Thm_MixedPB_greedy_then_seq_phragmen_ejr_plus
-- name    : MixedPB.greedy_then_seq_phragmen_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:53:28.239007+00:00
-- url     : https://prove2.me/theorems/671a7294-a48e-537c-b1d5-b57807508164
-- title:
--   Greedy + Seq-Phragmén satisfies $\frac{1-\alpha_G}{n}$-EJR+
-- statement:
--   The mixed rule *Greedy followed by Sequential Phragmén* satisfies $\tfrac{1-\alpha_G}{n}$-EJR+ up to any project.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$ ($|N|=n$), approval sets $A_i$, positive costs $c$, and budget $B$. Fix a greedy share $\alpha_G\in[0,1]$ and either Greedy variant.
--
--   1. Let $P_0$ be any outcome of Greedy with budget $\alpha_G B$, started from the empty set.
--   2. Let $Q$ be any outcome of the adapted Sequential Phragmén rule with total budget $B$, started from $P_0$ and the Equal-Split loads $\pi_i=\sum_{p\in P_0\cap A_i}c(p)/|N_p|$.
--
--   Then $Q$ satisfies $\gamma$-EJR+ up to any project with $\gamma=(1-\alpha_G)/n$: for every nonempty group $N'$ and every project $p\notin Q$ approved by all of $N'$, some $i\in N'$ satisfies
--
--   $$
--   \frac{1-\alpha_G}{n}\cdot\frac{|N'|\,B}{n}\;<\;c(Q\cap A_i)+c(p).
--   $$
--
--   This is the mixed-rule counterpart of the $1/n$-EJR+ guarantee of Sequential Phragmén. Since even plain Sequential Phragmén only achieves EJR+ at level $\Theta(1/n)$, the factor cannot be improved beyond a constant.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 (mixing Greedy with SeqPhragmen, Equal-Split initial budgets), Definition 3 (EJR+ up to any project) and the alpha-budget notion of Section 4

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_then_seq_phragmen_ejr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (αG : ℝ) (hαG0 : 0 ≤ αG) (hαG1 : αG ≤ 1)
    (P₀ Q : Finset P)
    (hG : IsGreedyOutcome I v (αG * I.budget) ∅ P₀)
    (hQ : IsSeqPhragmenOutcome I I.budget (equalSplitPayment I P₀) P₀ Q) :
    EJRPlus I ((1 - αG) / (n : ℝ)) Q := by sorry

end MixedPB
