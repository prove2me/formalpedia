-- Prove2me | Theorems.hex_75.hex_1c.Thm_MixedPB_seq_phragmen_fails_alpha_ejr_plus_above_one_half
-- name    : MixedPB.seq_phragmen_fails_alpha_ejr_plus_above_one_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:24:12.81195+00:00
-- url     : https://prove2.me/theorems/751cab77-44e4-5338-a522-69563de3a83b
-- title:
--   Sequential Phragmén fails $\alpha$-EJR+ up to any project for every $\alpha > 1/2$
-- statement:
--   [Sequential Phragmén](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219) cannot guarantee $\alpha$-EJR+ up to any project for any $\alpha>1/2$, even in the standard setting without pre-selected projects. This strengthens the claim of Section 6.4 that Sequential Phragmén does not satisfy EJR+X, which is the case $\alpha=1$.
--
--   For every $\alpha>\tfrac12$ there is a PB instance $I$ on which Sequential Phragmén, started from zero loads and no pre-selected projects with budget $B$, has an outcome, and every outcome $Q$ violates $\alpha$-EJR+ up to any project. That is, for some nonempty group $N'$ and some project $p\notin Q$ approved by all of $N'$,
--
--   $$
--   c(A_i\cap Q)+c(p)\le\alpha\,\frac{|N'|\,B}{n}\qquad\text{for every } i\in N'.
--   $$
--
--   **The instances.** For $k\ge1$ take $k$ voters. Voter $i$ approves a private project $q_i$ of cost $2k-1$ and a common project $c$ of cost $2k^2$. The budget is
--
--   $$
--   B=4k^2-k-1.
--   $$
--
--   Each $q_i$ is fully earned at time $2k-1$, strictly before $c$, whose earliest time is $2k$. So Sequential Phragmén buys all private projects first, after which $c$ no longer fits ($k(2k-1)+2k^2>B$). The whole electorate then certifies a violation with $c$ as soon as
--
--   $$
--   2k^2+2k-1\le\alpha B,
--   $$
--
--   which holds whenever $\alpha\ge\frac{k+2}{2k}$. Choosing $k\ge\frac{2}{2\alpha-1}$ covers every $\alpha>\tfrac12$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' ('As none of the above rules satisfy EJR+X ...'), quantitative strengthening; Appendix E paragraph 'Sequential Phragmén'

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

open MixedPB

namespace MixedPB

theorem seq_phragmen_fails_alpha_ejr_plus_above_one_half (α : ℝ) (hα : 1 / 2 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → ¬ EJRPlus I α Q := by sorry

end MixedPB
