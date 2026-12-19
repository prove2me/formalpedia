-- Prove2me | Theorems.hex_96.hex_61.Thm_PriorAgnosticAgg_fAlpha_admissible
-- name    : PriorAgnosticAgg.fAlpha_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:36:01.13232+00:00
-- url     : https://prove2.me/theorems/96616117-b962-558f-a036-c74ad8a5e4e5
-- title:
--   $f_\alpha$ is an admissible aggregator and $\mathrm{Reg}_{\Pi^{CI}}[f_\alpha]$ is attained on binary signals
-- statement:
--   **The log-odds aggregators are admissible, and their CI worst case is attained on binary signals.** For every $\alpha\in\mathbb R$, the log-odds aggregation function of Definition 3.1,
--   $$f_\alpha(x_1,x_2)=\frac{1}{1+\left(\frac{1-x_1}{x_1}\right)^{\alpha}\left(\frac{1-x_2}{x_2}\right)^{\alpha}}\qquad(x_1,x_2\in(0,1)),$$
--   extended to the boundary by the extended log-odds convention, satisfies:
--
--   1. $f_\alpha$ maps $[0,1]^2$ into $[0,1]$ (it is an aggregation function in the sense of Section 2);
--   2. $f_\alpha$ is Borel measurable on $\mathbb R^2$;
--   3. its worst-case regret over conditionally independent structures equals its worst-case regret over binary-signal ones:
--   $$\mathrm{Reg}_{\Pi^{CI}}[f_\alpha]=\mathrm{Reg}_{\Pi^{CI}\cap\{|\mathrm{supp}\,\pi_i|\le2\}}[f_\alpha].$$
--
--   Items 1–2 are the standing hypotheses of Lemma 3.3. Item 3 is the reduction the paper uses to evaluate $\mathrm{Reg}_{\Pi^{CI}}[f_\alpha]$ numerically (Figure 1, Theorem 3.2) over binary-signal structures.
--
--   **Formalization Note** `fAlpha α` is the platform definition, with boundary values $0$, $1$, and $\tfrac12$ for conflicting extreme reports; real powers are `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 (p. 8), Lemma 3.3 (p. 10), Figure 1 and Theorem 3.2 (pp. 10-11)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem fAlpha_admissible (α : ℝ) :
    IsAggFn (fAlpha α) ∧ Measurable (Function.uncurry (fAlpha α)) ∧
      RegCI.{u} (fAlpha α) = Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
