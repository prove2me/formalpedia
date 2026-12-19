-- Prove2me | Theorems.hex_66.hex_4b.Thm_MixedPB_greedy_cc_unit_cost_coverage_approximation
-- name    : MixedPB.greedy_cc_unit_cost_coverage_approximation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:32:50.966278+00:00
-- url     : https://prove2.me/theorems/664b2389-8be8-529b-a3f6-826ea8225695
-- title:
--   GreedyCC is a $(1-1/e)$-approximation of representation for unit costs
-- statement:
--   In the multiwinner case (unit costs), Greedy Chamberlin–Courant represents at least a $1-(1-1/k)^k\ge 1-1/e$ fraction of the voters that any committee of size $k$ represents.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$, approval sets $A_i$, and every project of cost $1$. Let the budget be $B=k$ for an integer $k\ge1$, so feasible outcomes are committees of at most $k$ projects. For a set $S$ of projects, write
--
--   $$
--   \mathrm{rep}(S)=\{i\in N: A_i\cap S\neq\emptyset\}
--   $$
--
--   for its represented voters. Let $Q$ be any outcome of GreedyCC run from the empty set with budget $k$, with ties broken arbitrarily. Then for every set $O$ of at most $k$ projects:
--
--   $$
--   |\mathrm{rep}(Q)|\;\ge\;\Big(1-\big(1-\tfrac1k\big)^k\Big)\,|\mathrm{rep}(O)|\;\ge\;\big(1-e^{-1}\big)\,|\mathrm{rep}(O)|.
--   $$
--
--   This is the classical Nemhauser–Wolsey–Fisher guarantee for greedy maximum coverage, stated for GreedyCC as defined in Appendix E of the paper. The fraction of represented voters (Definition 16) achieved by GreedyCC is therefore at least $1-1/e$ times the best possible on multiwinner instances. In contrast, with general costs it can be as low as $1/n$ times the optimum.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant) and Definition 16 (fraction of represented voters); greedy max-coverage bound of Nemhauser, Wolsey, Fisher (1978), Math. Programming 14, Theorem 4.2 / the (1-(1-1/k)^k) bound

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_unit_cost_coverage_approximation {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (k : ℕ) (hk : 0 < k) (hc : ∀ p, I.cost p = 1) (hB : I.budget = k)
    (Q : Finset P) (hQ : IsGreedyCCOutcome I I.budget ∅ Q)
    (O : Finset P) (hO : O.card ≤ k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * (representedVoters I O).card ≤ (representedVoters I Q).card ∧
    (1 - Real.exp (-1)) * (representedVoters I O).card ≤ (representedVoters I Q).card := by sorry

end MixedPB
