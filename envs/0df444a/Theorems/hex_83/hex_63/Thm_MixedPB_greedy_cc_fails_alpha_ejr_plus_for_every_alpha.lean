-- Prove2me | Theorems.hex_83.hex_63.Thm_MixedPB_greedy_cc_fails_alpha_ejr_plus_for_every_alpha
-- name    : MixedPB.greedy_cc_fails_alpha_ejr_plus_for_every_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:19:40.23684+00:00
-- url     : https://prove2.me/theorems/83637198-3c34-569b-a00e-a2f8662650b3
-- title:
--   GreedyCC violates alpha-budget EJR+ for every alpha
-- statement:
--   Greedy Chamberlin–Courant can violate $\alpha$-budget EJR+ up to any project for every $\alpha > 0$.
--
--   For every $\alpha > 0$ there is a participatory budgeting instance $I$ with budget $B$ with the following two properties.
--
--   1. GreedyCC (Appendix E) with budget $B$ started from $\emptyset$ has at least one outcome.
--   2. No such outcome $Q$ satisfies $\alpha$-budget EJR+ up to any project.
--
--   In the witness, a single voter approves two projects of cost $\varepsilon = \min(\alpha, 1)/2$ and the budget is $B = 1$. GreedyCC funds one of the two projects. The voter is then represented and the rule stops, although most of the budget is unspent. For the group consisting of that voter and the other project $q$,
--   $$
--   c(A_i \cap Q) + c(q) = 2\varepsilon \le \alpha = \alpha \frac{|N'| B}{n}.
--   $$
--
--   This formalizes the paper's explanation (Section 6.4, "Mixing Other Rules") of the poor EJR+ performance of GreedyCC. The rule "does not prioritize selecting projects that any particular voter approves of, beyond the first", so "any group of voters that approves several low-cost projects can cause $\alpha$-budget EJR+X violations for relatively small values of $\alpha$". The violation here holds for arbitrarily small $\alpha > 0$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' (explanation of GreedyCC behaviour) and Appendix E (definition of GreedyCC)

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

namespace MixedPB

theorem greedy_cc_fails_alpha_ejr_plus_for_every_alpha (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      ∀ Q, IsGreedyCCOutcome I I.budget ∅ Q → ¬ EJRPlus I α Q := by sorry

end MixedPB
