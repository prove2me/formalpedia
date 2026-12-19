-- Prove2me | Theorems.hex_8a.hex_e1.Thm_PriorAgnosticAgg_theorem_5_1_two_signals
-- name    : PriorAgnosticAgg.theorem_5_1_two_signals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:55:39.992489+00:00
-- url     : https://prove2.me/theorems/8ae1480a-b073-5a20-9007-3d30d082b047
-- title:
--   Theorem 5.1 on binary signals: known-marginal regret $\ge(5\sqrt5-11)/8$ for every rule
-- statement:
--   **Theorem 5.1, strengthened: binary signals suffice and no admissibility is needed.** Let $g$ be any rule that maps the two experts' marginal forecast distributions $(P_1,P_2)$ to a function $g(P_1,P_2):\mathbb R^2\to\mathbb R$. Then
--   $$
--   \sup\Big\{\ \mathrm{regret}\big(g(P_1^{\pi},P_2^{\pi}),\,I\big)\ :\ I\in\Pi^{CI},\ |\mathrm{supp}\,\pi_1|\le2,\ |\mathrm{supp}\,\pi_2|\le2\Big\}\ \ge\ \frac{5\sqrt5-11}{8}\approx0.0225,
--   $$
--   where the supremum ranges over all binary state spaces and all conditionally independent structures in which each expert's signal takes at most two values. Here $P_i^{\pi}$ is the law of expert $i$'s forecast $x_i(s_i)$ under $\pi$.
--
--   Theorem 5.1 (p. 20) states the bound for aggregation rules with values in $[0,1]$ over all conditionally independent structures. The adversary's two structures (Table 5) have binary signals and identical marginal forecast distributions (Eqn. (9)), so the bound already holds on the binary-signal subclass, and for rules with arbitrary real values. Knowing the marginals therefore cannot help even on the simplest structures.
--
--   **Formalization Note** `RegM g P` is the supremum in `EReal` of `regret (g P₁ P₂) I` over instances satisfying `P`, here `IsCI ∧ TwoSignals`; `g : MarginalAgg` is unrestricted.
-- source:
--   arXiv:2604.24517v2, Theorem 5.1 (p. 20), Table 5 and Eqn. (9) (pp. 21-22)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem theorem_5_1_two_signals (g : MarginalAgg) :
    (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
      ≤ RegM.{u} g (fun I => I.IsCI ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
