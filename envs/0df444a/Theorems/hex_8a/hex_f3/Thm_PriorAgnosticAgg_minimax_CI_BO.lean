-- Prove2me | Theorems.hex_8a.hex_f3.Thm_PriorAgnosticAgg_minimax_CI_BO
-- name    : PriorAgnosticAgg.minimax_CI_BO
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:46:08.291456+00:00
-- url     : https://prove2.me/theorems/8af3ce3b-5b64-58ed-82eb-e631d75bb529
-- title:
--   Minimax regret over $\Pi^{CI}\cap\Pi^{BO}$ is $(5\sqrt5-11)/8$, attained by $f_{pre}$
-- statement:
--   **Minimax regret for conditionally independent, Blackwell-ordered structures.** Over the class $\Pi^{CI}\cap\Pi^{BO}$ of information structures with an unknown binary state space that are both conditionally independent and Blackwell-ordered (one expert's signal is sufficient for the pair of signals), the minimax regret equals the Blackwell-ordered value of Corollary 4.1:
--
--   1. for every aggregation function $f:\mathbb R^2\to\mathbb R$,
--   $$\mathrm{Reg}_{\Pi^{CI}\cap\Pi^{BO}}[f]\ \ge\ \frac{5\sqrt5-11}{8};$$
--   2. the precision-weighted average scheme $f_{pre}$ of Arieli et al. (2018) attains it:
--   $$\mathrm{Reg}_{\Pi^{CI}\cap\Pi^{BO}}[f_{pre}]\ =\ \frac{5\sqrt5-11}{8}\approx0.0225 .$$
--
--   So imposing conditional independence on top of the Blackwell order leaves the minimax value unchanged. Together with Theorem 3.4, it also shows that the extra difficulty of the unknown-state CI problem ($\ge 31/1326\approx0.0234$) comes from structures in which neither expert is sufficient.
--
--   **Formalization Note** `Reg f P` is the supremum in `EReal` of the regret over instances satisfying `P`, here `IsCI ∧ IsBlackwellOrdered` with unrestricted states; `fPre` is the platform definition of the precision-weighted scheme (Corollary 4.1, p. 17).
-- source:
--   arXiv:2604.24517v2, Corollary 4.1 and the precision-weighted scheme f_pre (pp. 17-18); known-{0,1} lower bound of Arieli et al. (2018) quoted on pp. 2-3

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem minimax_CI_BO :
    (∀ f : ℝ → ℝ → ℝ, (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered)) ∧
      Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
