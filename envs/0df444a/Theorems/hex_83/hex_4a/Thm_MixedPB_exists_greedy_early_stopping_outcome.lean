-- Prove2me | Theorems.hex_83.hex_4a.Thm_MixedPB_exists_greedy_early_stopping_outcome
-- name    : MixedPB.exists_greedy_early_stopping_outcome
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:25:53.751853+00:00
-- url     : https://prove2.me/theorems/834a60e6-2073-5fc7-bf45-920dd9d01719
-- title:
--   Greedy with early stopping is well defined
-- statement:
--   **Greedy with early stopping is well defined**: from every set of pre-selected projects and for every budget, it has a terminating run.
--
--   Let $I$ be a participatory budgeting instance, $B_{\mathrm G}\in\mathbb R$ a budget and $P_0\subseteq P$. Greedy with early stopping (Section 3.2) repeatedly considers a most supported unselected project $p$. It selects $p$ if $c(P')+c(p)\le B_{\mathrm G}$ for the current selection $P'$, and otherwise "terminates as soon as the most supported unselected project is not affordable". When all projects are selected it stops as well. Then there exists an outcome $P^*$ of $\mathrm{Greedy}_{\mathrm{ES}}(B_{\mathrm G},P_0)$.
--
--   This complements the existence of standard Greedy outcomes and ensures that the early-stopping variant used in Sections 3.2 and 6.3 (and in Proposition 2) always produces an outcome.
--
--   **Formalization Note** Outcomes are end points of `GreedyRun` with the `earlyStopping` variant. Ties among most supported projects are broken arbitrarily.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 3.2 (PDF p. 6): Greedy with early stopping 'terminates as soon as the most supported unselected project is not affordable'

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem exists_greedy_early_stopping_outcome {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsGreedyOutcome I .earlyStopping B_G P₀ Pstar := by sorry

end MixedPB
