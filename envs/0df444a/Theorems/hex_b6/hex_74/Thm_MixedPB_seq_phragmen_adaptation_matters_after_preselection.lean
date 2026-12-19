-- Prove2me | Theorems.hex_b6.hex_74.Thm_MixedPB_seq_phragmen_adaptation_matters_after_preselection
-- name    : MixedPB.seq_phragmen_adaptation_matters_after_preselection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:38:34.392959+00:00
-- url     : https://prove2.me/theorems/b6745fa5-6766-5e14-8f73-949b8de18e71
-- title:
--   With pre-selection, original Seq-Phragmén differs from (and is worse than) the adapted rule
-- statement:
--   The paper's adaptation of Sequential Phragmén is needed: once a pre-selected set is present, the original rule can behave differently, and worse.
--
--   There exist an approval-based participatory budgeting instance $I$, a pre-selected set $P_0$, and a budget $B$ with the following properties. Both rules are started from $P_0$ with the Equal-Split initial loads
--
--   $$
--   \pi_i=\sum_{p\in P_0\cap A_i}\frac{c(p)}{|N_p|}.
--   $$
--
--   1. The adapted rule has an outcome. It counts each supporter as $\max(0,t-\ell_i)$ and updates loads to $\max(\ell_i,t)$.
--   2. The original rule also has an outcome. It counts each supporter as $t-\ell_i$ and updates loads to $t$.
--   3. Every adapted outcome $Q$ differs from every original outcome $Q'$, and the adapted one has strictly larger utilitarian welfare under cost satisfaction:
--   $$
--   \sum_i c(Q'\cap A_i)<\sum_i c(Q\cap A_i).
--   $$
--
--   A witness has two voters. Voter $0$ approves $p_0$ (cost $10$, pre-selected) and $a$ (cost $1$). Voter $1$ approves $a$ and $b$ (cost $3/2$). The budget is $B=23/2$.
--
--   Voter $0$ starts with load $10$. Under the original rule this load counts *negatively* towards $a$, so $b$ is bought first and $a$ no longer fits. Under the adapted rule, voter $1$ alone earns $a$ at time $1$.
--
--   This illustrates the paper's remark that the affordability condition must be adapted "in order to not count these voters negatively into the budget of the supporters of a project". Without pre-selection the two rules coincide.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen paragraph: 'we adapt the affordability condition slightly in order to not count these voters negatively') and Section 6.4 (Equal-Split initial budgets)

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_adaptation_matters_after_preselection :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)) (B : ℝ),
      (∃ Q, IsSeqPhragmenOutcome I B (equalSplitPayment I P₀) P₀ Q) ∧
      (∃ ℓf Q, SeqPhragmenOrigRun I B (equalSplitPayment I P₀) P₀ ℓf Q) ∧
      ∀ Q Q', IsSeqPhragmenOutcome I B (equalSplitPayment I P₀) P₀ Q →
        (∃ ℓf, SeqPhragmenOrigRun I B (equalSplitPayment I P₀) P₀ ℓf Q') →
          Q ≠ Q' ∧ welfare I Q' < welfare I Q := by sorry

end MixedPB
