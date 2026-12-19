-- Prove2me | Theorems.hex_95.hex_1c.Thm_MixedPB_seq_phragmen_original_fails_mixed_pjr_plus
-- name    : MixedPB.seq_phragmen_original_fails_mixed_pjr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:41:49.644173+00:00
-- url     : https://prove2.me/theorems/951c8a2a-1ec8-5e3b-b428-c9972d2d92dd
-- title:
--   Original Seq-Phragmén from pre-allocation loads fails mixed PJR+
-- statement:
--   Without the paper's adaptation, Sequential Phragmén started from pre-allocation loads loses its PJR+ guarantee.
--
--   There exist an approval-based participatory budgeting instance $I$ (voters $N$, $|N|=n$, approval sets $A_i$, costs $c$, budget $B$) and a pre-selected set $P_0$ with the following properties. The *original* Sequential Phragmén rule is started from $P_0$ with the Equal-Split loads $\pi_i=\sum_{p\in P_0\cap A_i}c(p)/|N_p|$ and budget $c(P_0)+B$, so $\alpha=1$. It counts $t-\ell_i$, without truncation at $0$, and resets loads to $t$.
--
--   1. The original rule has an outcome.
--   2. *Every* such outcome $Q$ violates PJR+ up to any project for the budget $B$: there are a nonempty $N'\subseteq N$ and a project $p\notin Q$ approved by all of $N'$ with
--   $$
--   c\Big(\big\{q\in Q: q\in A_i\text{ for some }i\in N'\big\}\Big)+c(p)\le\frac{|N'|\,B}{n}.
--   $$
--
--   The adapted rule of the paper always satisfies this guarantee from the same loads. So the adaptation is necessary for the proportionality guarantee, not only for welfare.
--
--   A witness has three voters and $B=3$. Voter $0$ approves the pre-selected $p_0$ (cost $10$) and $p$ (cost $1$). Voter $1$ approves only $p$. Voter $2$ approves only $q$ (cost $5/2$). Voter $0$'s load of $10$ counts negatively towards $p$, which therefore loses the race against $q$. Voter $1$, entitled to $B/n=1=c(p)$, gets nothing.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen: adapted affordability 'in order to not count these voters negatively') and Section 6.4 (Equal-Split initial budgets); PJR+ as in Brill & Peters (EC 2023)

import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_original_fails_mixed_pjr_plus :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      (∃ ℓf Q, SeqPhragmenOrigRun I (costSet I P₀ + 1 * I.budget) (equalSplitPayment I P₀) P₀ ℓf Q) ∧
      ∀ ℓf Q, SeqPhragmenOrigRun I (costSet I P₀ + 1 * I.budget) (equalSplitPayment I P₀) P₀ ℓf Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ ∃ p ∈ commonApproved I N' \ Q,
          costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p
            ≤ 1 * (N'.card : ℝ) * I.budget / (n : ℝ) := by sorry

end MixedPB
