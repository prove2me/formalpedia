-- Prove2me | Theorems.hex_86.hex_25.Thm_MixedPB_represented_fraction_basic_properties
-- name    : MixedPB.represented_fraction_basic_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:09:37.511854+00:00
-- url     : https://prove2.me/theorems/86254684-0311-56a8-86a8-8c8898fb040c
-- title:
--   Fraction of represented voters: bounds, monotonicity, GreedyCC
-- statement:
--   Basic properties of the [fraction of represented voters](p2m:definition/ba4cf876-311c-5884-bd3e-26da9933b58d) $\rho(P^*)=|\{i\in N: A_i\cap P^*\neq\emptyset\}|/n$ (Definition 16, Appendix G.5).
--
--   For every PB instance:
--
--   1. $0\le\rho(S)\le1$ for every set of projects $S$;
--   2. $\rho$ is monotone: $S\subseteq T$ implies $\rho(S)\le\rho(T)$;
--   3. $\rho(S)=1$ if and only if every voter approves some project of $S$;
--   4. every outcome $P^*$ of [Greedy Chamberlin–Courant](p2m:definition/481c495a-10b7-5a8b-b961-53e1fbfbc54e) (Appendix E, from any pre-selected set $P_0$ and with any budget $B$) either represents every voter ($\rho(P^*)=1$) or is exhaustive at $B$.
--
--   Item 2 means that adding projects, for example in a completion stage of a mixed rule, never lowers representation. Item 4 says that GreedyCC only stops early once it has achieved full representation, which is the objective it is designed for.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix G.5 'Further Experimental Results for Other Rules', Definition 16 (fraction of represented voters); Appendix E (GreedyCC stopping rule)

import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC

open MixedPB

namespace MixedPB

theorem represented_fraction_basic_properties {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) :
    (∀ S, 0 ≤ representedFraction I S ∧ representedFraction I S ≤ 1) ∧
    (∀ S T : Finset P, S ⊆ T → representedFraction I S ≤ representedFraction I T) ∧
    (∀ S, representedFraction I S = 1 ↔ ∀ i, (I.approvals i ∩ S).Nonempty) ∧
    (∀ (B : ℝ) (P₀ Pstar : Finset P), IsGreedyCCOutcome I B P₀ Pstar →
      representedFraction I Pstar = 1 ∨ ExhaustiveAt I B Pstar) := by sorry

end MixedPB
