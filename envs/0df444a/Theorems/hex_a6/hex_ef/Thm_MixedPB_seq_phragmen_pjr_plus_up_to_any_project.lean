-- Prove2me | Theorems.hex_a6.hex_ef.Thm_MixedPB_seq_phragmen_pjr_plus_up_to_any_project
-- name    : MixedPB.seq_phragmen_pjr_plus_up_to_any_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:38:13.71648+00:00
-- url     : https://prove2.me/theorems/a6eff309-455e-54c0-94a7-caebfab56ab2
-- title:
--   Seq-Phragmén satisfies PJR+ up to any project
-- statement:
--   Sequential Phragmén (Seq-Phragmén) satisfies PJR+ up to any project, the union version of EJR+.
--
--   Let $P^*$ be any outcome of Seq-Phragmén with total budget $B$, started from zero loads and $P_0=\emptyset$, under any tie-breaking. For every nonempty group $N'\subseteq N$ and every project $p\notin P^*$ approved by all members of $N'$,
--
--   $$
--   \frac{|N'|\,B}{n}\;<\;c\Big(P^*\cap\bigcup_{i\in N'}A_i\Big)+c(p).
--   $$
--
--   So the group as a whole receives its proportional share, up to any one of its commonly approved projects, but possibly in an unbalanced way among its members. This contrasts with `MixedPB.seq_phragmen_fails_alpha_ejr_plus_above_one_over_n`, which shows that the individual-satisfaction version (EJR+) holds only for $\alpha\le 1/n$.
--
--   **Formalization Note** Seq-Phragmén outcomes are given by `IsSeqPhragmenOutcome` with zero initial loads, from the definition module `Def_MixedPB_SeqPhragmen`. The union satisfaction $c(P^*\cap\bigcup_{i\in N'}A_i)$ is written as the cost of the projects of $P^*$ approved by at least one member of $N'$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Sequential Phragmen paragraph); PJR+ in the sense of Brill & Peters (EC 2023, Robust and Verifiable Proportionality Axioms for Multiwinner Voting), union-satisfaction analogue of Definition 3

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_pjr_plus_up_to_any_project {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Q : Finset P)
    (hQ : IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p := by sorry

end MixedPB
