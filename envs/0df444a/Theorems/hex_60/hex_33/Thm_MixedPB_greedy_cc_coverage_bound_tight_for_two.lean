-- Prove2me | Theorems.hex_60.hex_33.Thm_MixedPB_greedy_cc_coverage_bound_tight_for_two
-- name    : MixedPB.greedy_cc_coverage_bound_tight_for_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:46:47.947023+00:00
-- url     : https://prove2.me/theorems/60338689-b6a9-5ca7-821a-df33ae70dec9
-- title:
--   GreedyCC coverage bound $3/4$ is tight for $k=2$
-- statement:
--   The coverage guarantee $|\mathrm{rep}(Q)|\ge\big(1-(1-\tfrac1k)^k\big)\,|\mathrm{rep}(O)|$ for GreedyCC with unit costs is tight for $k=2$.
--
--   There are an approval-based participatory budgeting instance with unit project costs and budget $B=2$, a GreedyCC outcome $Q$, and a set $O$ of at most $2$ projects such that
--
--   $$
--   |\mathrm{rep}(Q)|=\Big(1-\big(1-\tfrac12\big)^2\Big)\,|\mathrm{rep}(O)|=\tfrac34\,|\mathrm{rep}(O)|,
--   $$
--
--   where $\mathrm{rep}(S)=\{i:A_i\cap S\neq\emptyset\}$ is the set of represented voters.
--
--   A witness has four voters $v_0,\dots,v_3$ and three projects: $p_0=\{v_0,v_1\}$, $p_1=\{v_2,v_3\}$ and $p_2=\{v_0,v_2\}$, each listed with its supporters. GreedyCC may first take $p_2$, because all three projects tie at two new voters. After that, $p_0$ and $p_1$ each add only one voter, so $Q=\{p_2,p_0\}$ represents $3$ voters. Meanwhile $O=\{p_0,p_1\}$ represents all $4$.
--
--   So the factor $1-(1-1/k)^k$ in the [coverage approximation theorem](p2m:theorem/664b2389-8be8-529b-a3f6-826ea8225695) cannot be improved for $k=2$, under arbitrary tie-breaking.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (GreedyCC) and Definition 16; tightness of the Nemhauser-Wolsey-Fisher (1978) greedy coverage bound for k=2

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_coverage_bound_tight_for_two :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = 2 ∧
      ∃ Q O : Finset (Fin m), IsGreedyCCOutcome I I.budget ∅ Q ∧ O.card ≤ 2 ∧
        ((representedVoters I Q).card : ℝ) = (1 - (1 - 1 / (2 : ℝ)) ^ 2) * (representedVoters I O).card := by sorry

end MixedPB
