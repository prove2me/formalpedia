-- Prove2me | Theorems.hex_91.hex_42.Thm_PriorAgnosticAgg_RegCI_eq_Reg_two_signals
-- name    : PriorAgnosticAgg.RegCI_eq_Reg_two_signals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:32:27.519493+00:00
-- url     : https://prove2.me/theorems/9142ced8-675e-5ee5-b49d-0ae661bd4a27
-- title:
--   Lemma 3.3, class form: $\mathrm{Reg}_{\Pi^{CI}}[f]$ is attained on binary signals
-- statement:
--   **Lemma 3.3 in class form: binary-signal structures are the worst case over all state spaces.** Let $f:[0,1]^2\to[0,1]$ be a Borel-measurable aggregation function. Then the worst-case regret of $f$ over all conditionally independent information structures, with every binary state space $\{\theta_1,\theta_2\}\subseteq[0,1]$ and arbitrary signal spaces, equals its worst-case regret over those in which each expert's signal takes at most two values:
--   $$
--   \mathrm{Reg}_{\Pi^{CI}}[f]\;=\;\sup\big\{\mathrm{regret}_f(I)\ :\ I\in\Pi^{CI},\ |\mathrm{supp}\,\pi_1|\le2,\ |\mathrm{supp}\,\pi_2|\le2\big\}.
--   $$
--
--   Lemma 3.3 (p. 10) states the reduction for a fixed state space $\Theta=\{\theta_1,\theta_2\}$. This theorem takes the supremum over all state spaces as well, giving the form in which the paper uses it in Sections 3.2–3.3: all worst-case regret computations for $\Pi^{CI}$ (Theorem 3.2, Figure 1, Table 2) may be carried out on binary-signal structures.
--
--   **Formalization Note** `RegCI f = Reg f IsCI`, both sides are suprema in `EReal`, and `TwoSignals` requires each signal to be supported on at most two points. Measurability of `uncurry f` is the condition under which the regret expectation is defined, as in `lemma_3_3`.
-- source:
--   arXiv:2604.24517v2, Lemma 3.3 (p. 10) and its use in Section 3.2 (pp. 10-13)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem RegCI_eq_Reg_two_signals (f : ℝ → ℝ → ℝ) (hf : IsAggFn f)
    (hfm : Measurable (Function.uncurry f)) :
    RegCI.{u} f = Reg.{u} f (fun I => I.IsCI ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
