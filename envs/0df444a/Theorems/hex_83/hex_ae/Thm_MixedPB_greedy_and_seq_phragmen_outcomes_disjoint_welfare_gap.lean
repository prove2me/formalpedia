-- Prove2me | Theorems.hex_83.hex_ae.Thm_MixedPB_greedy_and_seq_phragmen_outcomes_disjoint_welfare_gap
-- name    : MixedPB.greedy_and_seq_phragmen_outcomes_disjoint_welfare_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:10:25.425483+00:00
-- url     : https://prove2.me/theorems/83ae92f8-b62c-5114-8eed-d818afbfc1f9
-- title:
--   Greedy and Sequential Phragmén can select disjoint outcomes
-- statement:
--   Greedy and Sequential Phragmén can return disjoint outcomes on the same instance. In this instance, Greedy funds a project approved by every voter, while Sequential Phragmén funds only a cheap project approved by a single voter, and the cheap project then blocks the popular one.
--
--   There is an instance with $n=3$ voters, budget $B=3$, and two projects $a\neq b$ with the following properties.
--   1. Project $a$ is approved by all three voters, and project $b$ is approved by exactly one voter.
--   2. The outcomes of (standard) Greedy started from $\emptyset$ are exactly the single outcome $\{a\}$.
--   3. The outcomes of Sequential Phragmén started from $\emptyset$ with all loads equal to $0$ are exactly the single outcome $\{b\}$.
--
--   Both statements hold for every tie-breaking. Greedy ranks projects by their number of supporters. Sequential Phragmén ranks them by how quickly their supporters jointly earn the cost, that is, roughly by supporters per unit of cost. When a popular, expensive project competes with a cheap niche project, Sequential Phragmén buys the niche project first. Here that leaves too little money for the popular project, so Sequential Phragmén reaches one voter while Greedy reaches all three. This illustrates why the paper treats welfare-oriented and proportional rules as complementary and mixes them.
--
--   **Formalization Note** Concretely, $c(a)=3$ and $c(b)=1/10$. Sequential Phragmén is the adapted run `SeqPhragmenRun` with initial loads $0$ and no pre-selected projects, which coincides with the original rule.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Greedy), Appendix E (Sequential Phragmén) and Section 6.4.

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_and_seq_phragmen_outcomes_disjoint_welfare_gap :
    ∃ (I : Instance 3 (Fin 2)) (a b : Fin 2), a ≠ b ∧
      supporters I a = Finset.univ ∧ (supporters I b).card = 1 ∧
      (∀ T, GreedyRun I I.budget .standard ∅ T ↔ T = {a}) ∧
      (∀ T, (∃ ℓf, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T) ↔ T = {b}) := by sorry

end MixedPB
