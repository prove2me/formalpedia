-- Prove2me | Theorems.hex_9e.hex_95.Thm_MixedPB_greedy_cc_coverage_bound_tight_for_three
-- name    : MixedPB.greedy_cc_coverage_bound_tight_for_three
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:17:26.639654+00:00
-- url     : https://prove2.me/theorems/9e958a39-ad53-5be7-af8b-c9cb233f94cb
-- title:
--   GreedyCC coverage bound $1-(1-1/k)^k$ is tight for $k=3$
-- statement:
--   The coverage guarantee $|\mathrm{rep}(Q)|\ge\big(1-(1-\tfrac1k)^k\big)\,|\mathrm{rep}(O)|$ for GreedyCC with unit costs is tight for $k=3$.
--
--   There are an approval-based participatory budgeting instance with unit project costs and budget $B=3$, a GreedyCC outcome $Q$ (starting from no pre-selected projects), and a set $O$ of at most $3$ projects such that
--
--   $$
--   |\mathrm{rep}(Q)|=\Big(1-\big(1-\tfrac13\big)^3\Big)\,|\mathrm{rep}(O)|=\tfrac{19}{27}\,|\mathrm{rep}(O)|,
--   $$
--
--   where $\mathrm{rep}(S)=\{i:A_i\cap S\neq\emptyset\}$ is the set of represented voters.
--
--   A witness has $27$ voters split into three blocks $O_1,O_2,O_3$ of nine, and six projects. Three projects are the blocks themselves. A fourth, $G_1$, takes three voters from each block, and a fifth, $G_2$, takes two further voters from each block. The sixth, $G_3$, takes four further voters. At every step the greedy choice ties with the remaining blocks: $9$ new voters, then $6$, then $4$. So GreedyCC may select $Q=\{G_1,G_2,G_3\}$, which represents $9+6+4=19$ voters, while $O=\{O_1,O_2,O_3\}$ represents all $27$.
--
--   So the factor $1-(1-1/k)^k$ in the [coverage approximation theorem](p2m:theorem/664b2389-8be8-529b-a3f6-826ea8225695) cannot be improved for $k=3$ under arbitrary tie-breaking, extending the [case $k=2$](p2m:theorem/60338689-b6a9-5ca7-821a-df33ae70dec9).
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (GreedyCC) and Definition 16; tightness of the Nemhauser-Wolsey-Fisher (1978) greedy coverage bound for k=3

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_coverage_bound_tight_for_three :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = 3 ∧
      ∃ Q O : Finset (Fin m), IsGreedyCCOutcome I I.budget ∅ Q ∧ O.card ≤ 3 ∧
        ((representedVoters I Q).card : ℝ) = (1 - (1 - 1 / (3 : ℝ)) ^ 3) * (representedVoters I O).card := by sorry

end MixedPB
