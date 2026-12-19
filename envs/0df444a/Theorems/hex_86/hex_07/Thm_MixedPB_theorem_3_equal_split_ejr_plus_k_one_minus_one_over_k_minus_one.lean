-- Prove2me | Theorems.hex_86.hex_07.Thm_MixedPB_theorem_3_equal_split_ejr_plus_k_one_minus_one_over_k_minus_one
-- name    : MixedPB.theorem_3_equal_split_ejr_plus_k_one_minus_one_over_k_minus_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:32:30.802642+00:00
-- url     : https://prove2.me/theorems/86073288-72a5-5001-825a-3b3c586d4fd5
-- title:
--   Theorem 3 with standard Greedy: factor $1-\frac{1}{k-1}$ for EJR+ up to $k$ projects
-- statement:
--   **Theorem 3 for standard Greedy, up to $k$ projects: a factor of $1-\frac{1}{k-1}$ for every $k\ge3$.**
--
--   Run Greedy with budget $B_G\ge0$ from $\emptyset$; any variant and any tie-breaking are allowed. Let $P_0$ be its outcome. Then run MES with cost satisfaction from $P_0$, using:
--
--   - Equal-Split payments $\pi$;
--   - a pre-allocation profile $b$ (Definition 7);
--   - the resulting minimum voter budget share $\alpha_E$ (Definition 9).
--
--   Then, for every integer $k\ge3$, the final outcome $P^*$ satisfies
--   $$
--   \Bigl(1-\frac{1}{k-1}\Bigr)\alpha_E\text{-budget EJR+ up to } k \text{ projects.}
--   $$
--
--   Together with the upper bound that [the guarantee fails for every factor above $1-\frac{1}{4k}$](p2m:theorem/ee6ecafe-6a63-5223-a635-e30591ee74e5), this shows that the best uniform factor for standard Greedy is $1-\Theta(1/k)$. For early-stopping Greedy the full factor $1$ holds for every $k\ge2$ (the source's Theorem 3). For small $k$, sharper constants are known: [$0.7255$, $0.8225$, $0.869$ for $k=2,3,4$](p2m:theorem/09e0960a-8280-5a99-b49c-db306fb1f92e), and [exactly $\tfrac12$ for $k=1$](p2m:theorem/f7832587-bbb3-5d23-91a0-322debf7ecca).
--
--   **Formalization Note** The factor is written `αE * (1 - 1 / ((k : ℝ) - 1))` and the hypothesis is `3 ≤ k`. The factor vanishes at $k=2$, so the statement for $k=2$ would be trivial.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Theorem 3 (Greedy followed by MES with Equal-Split pre-allocation; EJR+ up to two projects), Definitions 7-9; uniform factor for standard Greedy up to k projects.

import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem theorem_3_equal_split_ejr_plus_k_one_minus_one_over_k_minus_one {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar)
    (k : ℕ) (hk : 3 ≤ k) :
    EJRPlusK I (αE * (1 - 1 / ((k : ℝ) - 1))) k Pstar := by sorry

end MixedPB
