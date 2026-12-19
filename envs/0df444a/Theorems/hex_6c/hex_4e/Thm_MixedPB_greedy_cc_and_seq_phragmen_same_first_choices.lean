-- Prove2me | Theorems.hex_6c.hex_4e.Thm_MixedPB_greedy_cc_and_seq_phragmen_same_first_choices
-- name    : MixedPB.greedy_cc_and_seq_phragmen_same_first_choices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:30:50.554999+00:00
-- url     : https://prove2.me/theorems/6c4e611a-de01-5832-b301-6baa7b7a667a
-- title:
--   Greedy-CC and Sequential Phragmén have the same first choices
-- statement:
--   Greedy Chamberlin–Courant and Sequential Phragmén (with zero initial loads) have exactly the same possible first choices from the empty outcome.
--
--   Let $I$ be an instance and $B$ a budget. For a project $p$, the following are equivalent.
--   1. Greedy-CC can select $p$ first. That is, $p$ is affordable ($c(p)\le B$), and $p$ maximizes the score $|N_q|/c(q)$ among the affordable projects, where every voter is still unrepresented.
--   2. Sequential Phragmén, started from $\emptyset$ with all loads $0$, can select $p$ first. That is, $p$ is affordable, and there is a time $t$ at which the supporters of $p$ have earned exactly $c(p)$, while no affordable project is fully earned at any earlier time.
--
--   Both conditions say that $p$ maximizes approval value for money $|N_p|/c(p)$, which is also the first choice of Value-Greedy for $\mu\equiv1$. The three rules therefore start identically, and they differ only in how they discount voters after the first purchase: Greedy-CC ignores voters who are already represented, while Sequential Phragmén accounts for loads.
--
--   **Formalization Note** Item 1 is the Greedy-CC step condition at $S=\emptyset$ (`greedyCCScore I ∅`), and item 2 is the `SeqPhragmenRun.step` condition with loads `fun _ => 0`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant and Sequential Phragmén) and Section 7.2.

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_and_seq_phragmen_same_first_choices {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (p : P) :
    (AffordableAt I B ∅ p ∧
        ∀ q, AffordableAt I B ∅ q → greedyCCScore I ∅ q ≤ greedyCCScore I ∅ p) ↔
      (AffordableAt I B ∅ p ∧ ∃ t, phragmenEarned I (fun _ => 0) p t = I.cost p ∧
        ∀ q, AffordableAt I B ∅ q → ∀ s < t, phragmenEarned I (fun _ => 0) q s < I.cost q) := by sorry

end MixedPB
