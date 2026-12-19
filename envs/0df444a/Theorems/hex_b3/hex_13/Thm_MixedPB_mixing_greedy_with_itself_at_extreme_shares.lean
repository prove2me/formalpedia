-- Prove2me | Theorems.hex_b3.hex_13.Thm_MixedPB_mixing_greedy_with_itself_at_extreme_shares
-- name    : MixedPB.mixing_greedy_with_itself_at_extreme_shares
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:34:26.56099+00:00
-- url     : https://prove2.me/theorems/b313d0aa-9a49-5100-a8ba-ee8d76012f31
-- title:
--   Mixing Greedy with itself at shares 0 and 1 is Greedy
-- statement:
--   At the two extreme budget shares, mixing standard Greedy with itself is just Greedy.
--
--   Let $I$ be a participatory budgeting instance with positive project costs, and let $B$ be a budget. Write $\mathrm{Greedy}(B', P_0)$ for the set of outcomes of standard Greedy (with arbitrary tie-breaking) started from $P_0$ with budget limit $B'$. Consider the mixed rule $\mathrm{Mix}^{G}([\alpha_G B, B]) = [\mathrm{Greedy}, \mathrm{Greedy}]$.
--
--   1. **Share $\alpha_G = 1$** (rule budgets $[B, B]$). For every pre-selected set $P_0$ and every set $Q$,
--   $$
--   \exists\, T \in \mathrm{Greedy}(B, P_0) \text{ with } Q \in \mathrm{Greedy}(B, T) \iff Q \in \mathrm{Greedy}(B, P_0).
--   $$
--   2. **Share $\alpha_G = 0$** (rule budgets $[0, B]$). For every set $Q$,
--   $$
--   \exists\, T \in \mathrm{Greedy}(0, \emptyset) \text{ with } Q \in \mathrm{Greedy}(B, T) \iff Q \in \mathrm{Greedy}(B, \emptyset).
--   $$
--
--   The paper notes this when it studies the effect of splitting the budget: for $\alpha_G \in \{0, 1\}$ the mixed rule $\mathrm{Mix}^G$ coincides with Greedy, so the experiments vary $\alpha_G$ strictly between these endpoints. Part 1 holds because a standard Greedy outcome is exhaustive, so a second Greedy stage with the same budget adds nothing. Part 2 holds because nothing is affordable with budget $0$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix 'Effects of Splitting the Budget', paragraph 'Mixing Greedy with Itself' ('for values 0 and 1 of alpha_G the mixed rule Mix^G is just the Greedy rule')

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem mixing_greedy_with_itself_at_extreme_shares {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) :
    (∀ P₀ Q : Finset P, (∃ T, IsGreedyOutcome I .standard B P₀ T ∧
        IsGreedyOutcome I .standard B T Q) ↔ IsGreedyOutcome I .standard B P₀ Q) ∧
    (∀ Q : Finset P, (∃ T, IsGreedyOutcome I .standard 0 ∅ T ∧
        IsGreedyOutcome I .standard B T Q) ↔ IsGreedyOutcome I .standard B ∅ Q) := by sorry

end MixedPB
