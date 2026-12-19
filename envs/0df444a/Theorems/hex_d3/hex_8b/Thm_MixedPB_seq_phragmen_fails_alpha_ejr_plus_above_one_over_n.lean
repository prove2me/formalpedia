-- Prove2me | Theorems.hex_d3.hex_8b.Thm_MixedPB_seq_phragmen_fails_alpha_ejr_plus_above_one_over_n
-- name    : MixedPB.seq_phragmen_fails_alpha_ejr_plus_above_one_over_n
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:20:04.740642+00:00
-- url     : https://prove2.me/theorems/d38b3815-dbc7-5646-9b5c-2e6fd67174e3
-- title:
--   Seq-Phragmén on $n$ voters fails $\alpha$-EJR+ for every $\alpha>1/n$ (tight)
-- statement:
--   For every number of voters $n\ge1$ and every $\alpha>1/n$, Sequential Phragmén (Seq-Phragmén) can violate $\alpha$-EJR+ up to any project.
--
--   Precisely, there is a participatory-budgeting instance with $n$ voters and total budget $B$ for which Seq-Phragmén has at least one outcome, started from zero loads and $P_0=\emptyset$. Moreover, **every** such outcome $P^*$ violates $\alpha$-EJR+ up to any project.
--
--   Together with `MixedPB.seq_phragmen_ejr_plus_for_small_groups`, which shows that every Seq-Phragmén outcome satisfies $\tfrac1n$-EJR+ up to any project, this gives the exact threshold for each fixed $n$:
--
--   $$
--   \sup\{\alpha:\ \text{Seq-Phragmén always satisfies }\alpha\text{-EJR+ up to any project on }n\text{ voters}\}=\frac1n.
--   $$
--
--   A witness instance has $B=Mn$ for a large integer $M$, namely $M\ge (n+1)/(\alpha n-1)$:
--
--   1. each voter owns $M$ private projects of cost $1$;
--   2. one common project $p$, approved by all voters, costs $n+1$.
--
--   Seq-Phragmén always prefers a private project of a least-loaded voter to $p$. That private project is earned one time unit after the minimum load, while $p$ needs more than $n$ such units in total. The rule therefore exhausts the budget on private projects. Each voter ends with satisfaction at most $M$, and the electorate certifies a violation via $p$:
--
--   $$
--   M+(n+1)\;\le\;\alpha nM=\alpha\,\frac{|N|\,B}{n}.
--   $$
--
--   **Formalization Note** Seq-Phragmén outcomes are given by `IsSeqPhragmenOutcome` with zero initial loads, from the definition module `Def_MixedPB_SeqPhragmen`, which allows arbitrary tie-breaking. The claim holds for every outcome. Projects are indexed by `Fin (M*n+1)`: project $q<Mn$ belongs to voter $\lfloor q/M\rfloor$, and project $Mn$ is the common one.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen paragraph), Section 6.4, Definition 3 (alpha-EJR+ up to any project); tight complement of seq_phragmen_ejr_plus_for_small_groups

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_fails_alpha_ejr_plus_above_one_over_n (n : ℕ) (hn : 1 ≤ n) (α : ℝ)
    (hα : 1 / (n : ℝ) < α) :
    ∃ (m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → ¬ EJRPlus I α Q := by sorry

end MixedPB
