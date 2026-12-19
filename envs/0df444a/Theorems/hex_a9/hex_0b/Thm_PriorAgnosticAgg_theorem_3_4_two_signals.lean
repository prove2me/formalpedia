-- Prove2me | Theorems.hex_a9.hex_0b.Thm_PriorAgnosticAgg_theorem_3_4_two_signals
-- name    : PriorAgnosticAgg.theorem_3_4_two_signals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:52:46.681624+00:00
-- url     : https://prove2.me/theorems/a90ba8c5-53ce-535a-8692-36cba764bafd
-- title:
--   Theorem 3.4 on binary signals: $\mathrm{Reg}_{\Pi^{CI},2\text{-signal}}[f]\ge31/1326$ for every $f$
-- statement:
--   **Theorem 3.4, strengthened: binary signals suffice and no admissibility is needed.** For every function $f:\mathbb R^2\to\mathbb R$,
--   $$
--   \sup\Big\{\ \mathbb E_I\big[(f(x_1,x_2)-\mathbb E[\theta\mid s_1,s_2])^2\big]\ :\ I\in\Pi^{CI},\ |\mathrm{supp}\,\pi_1|\le2,\ |\mathrm{supp}\,\pi_2|\le2\Big\}\ \ge\ \frac{31}{1326}\approx0.023379,
--   $$
--   where the supremum ranges over all binary state spaces $\{\theta_1,\theta_2\}\subseteq[0,1]$ and all conditionally independent structures in which each expert's signal takes at most two values.
--
--   Theorem 3.4 (p. 13) asserts $\inf_f\mathrm{Reg}_{\Pi^{CI}}[f]\ge31/1326$ over aggregation functions $f:[0,1]^2\to[0,1]$. Its two adversarial structures (Table 3) have binary signals. Hence the bound already holds on the binary-signal subclass that Lemma 3.3 reduces the upper-bound analysis to, and it holds for arbitrary real-valued $f$, not only for those mapping into $[0,1]$. So the gap between the paper's upper bound $0.025512$ and its lower bound concerns the binary-signal program alone.
--
--   **Formalization Note** `Reg f P` is the supremum in `EReal` of the regret over instances satisfying `P`, here `IsCI ∧ TwoSignals`; no hypothesis on $f$.
-- source:
--   arXiv:2604.24517v2, Theorem 3.4 (p. 13), Table 3 (p. 14), Lemma 3.3 (p. 10)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem theorem_3_4_two_signals (f : ℝ → ℝ → ℝ) :
    ((31 / 1326 : ℝ) : EReal) ≤ Reg.{u} f (fun I => I.IsCI ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
