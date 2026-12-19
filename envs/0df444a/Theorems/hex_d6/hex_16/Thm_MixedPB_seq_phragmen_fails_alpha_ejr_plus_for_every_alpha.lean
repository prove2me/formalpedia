-- Prove2me | Theorems.hex_d6.hex_16.Thm_MixedPB_seq_phragmen_fails_alpha_ejr_plus_for_every_alpha
-- name    : MixedPB.seq_phragmen_fails_alpha_ejr_plus_for_every_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:05:08.961105+00:00
-- url     : https://prove2.me/theorems/d616e643-543e-545d-91cc-5be839c2900b
-- title:
--   Seq-Phragmén fails $\alpha$-EJR+ up to any project for every $\alpha>0$
-- statement:
--   Sequential Phragmén (Seq-Phragmén) has no $\alpha$-EJR+ up to any project guarantee for any $\alpha>0$, even when run without pre-selected projects.
--
--   For every $\alpha>0$ there is a participatory-budgeting instance with total budget $B$ for which Seq-Phragmén has at least one outcome, started from zero loads and $P_0=\emptyset$. Moreover, **every** such outcome $P^*$ violates $\alpha$-EJR+ up to any project: some group $N'$ and some project $p\notin P^*$ approved by all of $N'$ satisfy
--
--   $$
--   c(A_i\cap P^*)+c(p)\;\le\;\alpha\,\frac{|N'|\,B}{n}\qquad\text{for all } i\in N'.
--   $$
--
--   A witness family takes $K\ge \max(3/\alpha,1)$ voters and budget $B=K^2$:
--
--   1. each voter owns $K$ private projects of cost $1$;
--   2. one common project $p$, approved by everyone, costs $K+1$.
--
--   Let $L$ be the smallest current load. A private project of a least-loaded voter is earned at time $L+1$. The common project $p$ is earned only after time $L+1$, because $K$ voters each contribute at most $1$ by that time while $c(p)=K+1$. Hence Seq-Phragmén always prefers a private project, and buys private projects until the budget is spent.
--
--   Every voter ends with cost satisfaction at most $K$. The whole electorate, which is entitled to $\alpha B=\alpha K^2\ge 3K$, then certifies a violation via $p$, since $K+(K+1)<3K$.
--
--   This strengthens the failure of Seq-Phragmén for $\alpha>1/2$ to every $\alpha>0$. On the proportionality axis, Seq-Phragmén therefore behaves like Greedy, GreedyCC, and BOS rather than like the Method of Equal Shares, which matches the weaker proportionality observed for it empirically in Section 6.4.
--
--   **Formalization Note** Seq-Phragmén outcomes are given by `IsSeqPhragmenOutcome` with zero initial loads, from the definition module `Def_MixedPB_SeqPhragmen`, which allows arbitrary tie-breaking. The claim is stated for every outcome. Projects are indexed by `Fin (K*K+1)`: project $q<K^2$ belongs to voter $\lfloor q/K\rfloor$, and project $K^2$ is the common one.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen paragraph) and Section 6.4 (other rules: 'none of the above rules satisfy EJR+X'); Definition 3 (EJR+ up to any project)

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_fails_alpha_ejr_plus_for_every_alpha (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → ¬ EJRPlus I α Q := by sorry

end MixedPB
