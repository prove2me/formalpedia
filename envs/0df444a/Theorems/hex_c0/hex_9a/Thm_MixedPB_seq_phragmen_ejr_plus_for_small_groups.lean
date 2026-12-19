-- Prove2me | Theorems.hex_c0.hex_9a.Thm_MixedPB_seq_phragmen_ejr_plus_for_small_groups
-- name    : MixedPB.seq_phragmen_ejr_plus_for_small_groups
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:07:33.684825+00:00
-- url     : https://prove2.me/theorems/c09a1b00-5d77-503e-a08b-fdb197ccdad6
-- title:
--   Seq-Phragmén satisfies $\alpha$-EJR+ for groups with $\alpha|N^\prime|\le 1$, hence $\frac1n$-EJR+
-- statement:
--   This theorem gives a positive proportionality guarantee for Sequential Phragmén (Seq-Phragmén) without pre-selected projects. The guarantee is weak but tight up to a constant factor.
--
--   Let $P^*$ be any outcome of Seq-Phragmén with total budget $B$, started from zero loads and $P_0=\emptyset$, under any tie-breaking. Let $\alpha\in\mathbb R$ and let $N'\subseteq N$ be a nonempty group with $\alpha\,|N'|\le 1$. Then for every project $p\notin P^*$ approved by all members of $N'$, some $i\in N'$ satisfies
--
--   $$
--   \alpha\,\frac{|N'|\,B}{n}\;<\;c(A_i\cap P^*)+c(p).
--   $$
--
--   So Seq-Phragmén satisfies $\alpha$-EJR+ up to any project for all groups of size at most $1/\alpha$. In particular, with $\alpha=1/n$ it satisfies
--
--   $$
--   \tfrac1n\text{-EJR+ up to any project.}
--   $$
--
--   The bound is tight up to a constant. The instances of `MixedPB.seq_phragmen_fails_alpha_ejr_plus_for_every_alpha` with $K$ voters violate $\alpha$-EJR+ already for $\alpha\ge 3/K$. The proportionality guarantee of Seq-Phragmén is therefore $\Theta(1/n)$. In contrast, the Method of Equal Shares achieves $\alpha=1$.
--
--   **Formalization Note** Seq-Phragmén outcomes are given by `IsSeqPhragmenOutcome` with zero initial loads, from the definition module `Def_MixedPB_SeqPhragmen`, and EJR+ is `EJRPlus` from `Def_MixedPB_EJRPlus`. The first conjunct is the group-size form. The second is the specialization $\alpha=1/n$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen paragraph) and Definition 3 (alpha-EJR+ up to any project); new positive bound complementing Section 6.4

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_ejr_plus_for_small_groups {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Q : Finset P)
    (hQ : IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) (α : ℝ) :
    (∀ N' : Finset (Fin n), N'.Nonempty → α * (N'.card : ℝ) ≤ 1 →
      ∀ p ∈ commonApproved I N' \ Q, ∃ i ∈ N',
        α * (N'.card : ℝ) * I.budget / (n : ℝ) < costSatisfaction I i Q + I.cost p) ∧
    EJRPlus I (1 / (n : ℝ)) Q := by sorry

end MixedPB
