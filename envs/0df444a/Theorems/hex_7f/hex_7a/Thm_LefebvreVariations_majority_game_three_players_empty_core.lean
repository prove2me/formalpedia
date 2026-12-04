-- Prove2me | Theorems.hex_7f.hex_7a.Thm_LefebvreVariations_majority_game_three_players_empty_core
-- name    : LefebvreVariations.majority_game_three_players_empty_core
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:18:20.80575+00:00
-- url     : https://prove2.me/theorems/7f7a7ea6-dc95-54a1-b7ac-39869d28c470
-- title:
--   Lefebvre's variations: the three-player majority game has an empty core
-- statement:
--   In the three-player majority game, a coalition earns $1$ if it has at least two players and $0$ otherwise. No payoff vector $x\in\mathbb R^3$ with $\sum_i x_i=1$ is in the core, that is, satisfies $x_i\ge0$ for all $i$ and $x_i+x_j\ge1$ for all $i\neq j$:
--   $$\neg\,\exists x\in\mathbb R^3:\ \ \sum_i x_i=1,\ \ x_i\ge0\ \ \forall i,\ \ x_i+x_j\ge1\ \ \forall i\ne j.$$
--
--   Adding the three pair constraints gives $2\sum_i x_i\ge3$, contradicting $\sum_i x_i=1$. The game is the standard example showing that cooperative games can have an empty core, and it is not balanced: the three pairs form a balanced collection of weight $\tfrac12$ each whose total worth $3\cdot\tfrac12=\tfrac32$ exceeds $v(N)=1$.
--
--   **Formalization Note** The core is written out directly from the characteristic function: efficiency, nonnegativity for singletons, and the three two-player constraints. The grand coalition's constraint is the equality $\sum_i x_i=1$, the empty coalition imposes none.
--
--   **Why this is a variation.** Variation on the open platform problem ShapleyScarf.CoreExistence.balanced_game_core_nonempty (a balanced NTU game has a non-empty core), played at its smallest size on the other side: the three-player majority game, which is not balanced and has an empty core. This shows the balancedness hypothesis cannot be dropped. No formal implication from the parent is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   J. von Neumann and O. Morgenstern, Theory of Games and Economic Behavior (1944): the three-person majority game with empty core; O. Bondareva (1963) and L. S. Shapley (1967): balancedness characterizes games with non-empty core (both cited from memory). The argument given in the text is a one-line summation.

import Mathlib

namespace LefebvreVariations

/-- The three-player majority game has an empty core. Its characteristic function is `v(S) = 1`
when `S` has at least two players and `0` otherwise; a core point is a payoff vector `x` with
`∑ x = v(N) = 1`, `x i ≥ 0` for each player and `x i + x j ≥ 1` for each pair. No such `x` exists.
Source: von Neumann and Morgenstern, *Theory of Games and Economic Behavior* (1944), the
three-person majority game; Bondareva (1963) and Shapley (1967) for balancedness as the exact
criterion for a non-empty core (cited from memory). -/
theorem majority_game_three_players_empty_core :
    ¬ ∃ x : Fin 3 → ℝ, ∑ i, x i = 1 ∧ (∀ i, 0 ≤ x i) ∧ ∀ i j, i ≠ j → 1 ≤ x i + x j := by
  sorry

end LefebvreVariations
