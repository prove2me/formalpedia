-- Prove2me | Theorems.hex_ad.hex_55.Thm_MixedPB_greedy_cc_coverage_bound_tight
-- name    : MixedPB.greedy_cc_coverage_bound_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:26:22.412759+00:00
-- url     : https://prove2.me/theorems/ad55606c-1d4f-501b-97d3-514b11175478
-- title:
--   GreedyCC coverage bound $1-(1-1/k)^k$ is tight for every $k$
-- statement:
--   The coverage guarantee $|\mathrm{rep}(Q)|\ge\big(1-(1-\tfrac1k)^k\big)\,|\mathrm{rep}(O)|$ for GreedyCC with unit costs and budget $k$ is tight for **every** $k\ge1$.
--
--   For every integer $k\ge 1$ there are an approval-based participatory budgeting instance with unit project costs and budget $B=k$, a GreedyCC outcome $Q$ (starting from no pre-selected projects), and a set $O$ of at most $k$ projects such that
--
--   $$
--   |\mathrm{rep}(Q)|=\Big(1-\big(1-\tfrac1k\big)^k\Big)\,|\mathrm{rep}(O)| ,
--   $$
--
--   where $\mathrm{rep}(S)=\{i:A_i\cap S\neq\emptyset\}$ is the set of represented voters (Definition 16).
--
--   The witness has $k\cdot k^{k-1}=k^k$ voters, arranged in $k$ blocks of $k^{k-1}$. Inside each block, voters have a level $r\in\{0,\dots,k^{k-1}-1\}$. Let $u_j=k^{k-1-j}(k-1)^j$, so $u_0=k^{k-1}$ and $u_{j+1}=u_j(1-\tfrac1k)$. There are $2k$ projects:
--
--   1. the $k$ blocks themselves, which together form $O$;
--   2. for $j<k-1$, the project $G_j$ of all voters with level in $[u_{j+1},u_j)$, from every block;
--   3. the project $G_{k-1}$ of the voters of the first block with level below $u_{k-1}$.
--
--   At step $j$, every block and the project $G_j$ each reach exactly $u_j$ unrepresented voters. So GreedyCC (with arbitrary tie-breaking) may select $Q=\{G_0,\dots,G_{k-1}\}$, which represents $k^k-(k-1)^k$ voters, while $O$ represents all $k^k$.
--
--   Hence the factor $1-(1-1/k)^k$ in the [coverage approximation theorem](p2m:theorem/664b2389-8be8-529b-a3f6-826ea8225695) cannot be improved for any $k$. This generalizes the cases [$k=2$](p2m:theorem/60338689-b6a9-5ca7-821a-df33ae70dec9) and [$k=3$](p2m:theorem/9e958a39-ad53-5be7-af8b-c9cb233f94cb). Together with the fact that [$1-(1-1/k)^k$ decreases to $1-1/e$](p2m:theorem/9ce7f89f-5656-577d-b713-66db6c030cc4), this shows that $1-1/e$ is the best $k$-independent constant.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (GreedyCC) and Definition 16; tightness of the Nemhauser-Wolsey-Fisher (1978) greedy coverage bound for every k

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_coverage_bound_tight (k : ℕ) (hk : 1 ≤ k) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = k ∧
      ∃ Q O : Finset (Fin m), IsGreedyCCOutcome I I.budget ∅ Q ∧ O.card ≤ k ∧
        ((representedVoters I Q).card : ℝ) =
          (1 - (1 - 1 / (k : ℝ)) ^ k) * (representedVoters I O).card := by sorry

end MixedPB
