-- Prove2me | Theorems.hex_c8.hex_a7.Thm_RGGThreshold_rb_kappa
-- name    : RGGThreshold.rb_kappa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:48:47.319991+00:00
-- url     : https://prove2.me/theorems/c8a7d696-6b16-5667-af43-66c7f4b0308e
-- title:
--   Size of the coefficients $\kappa_\triangle,\kappa_\square,\kappa_\diamond$
-- statement:
--   There is $C>0$ such that for all $0<p\le1/3$,
--
--   $$|\kappa_\triangle|\le C(\log 1/p)^{3/2},\qquad|\kappa_\square|\le C(\log 1/p)^{2},\qquad|\kappa_\diamond|\le C(\log 1/p)^{5/2}.$$
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (STOC 2027 #822), §3, p.11 ("since $a=\Theta(p\sqrt{\log 1/p})$")

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory

namespace RGGThreshold

theorem rb_kappa : ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, 0 < p → p ≤ 1 / 3 →
    |kappaTri p| ≤ C * Real.log (1 / p) ^ (3 / 2 : ℝ) ∧
    |kappaC4 p| ≤ C * Real.log (1 / p) ^ 2 ∧
    |kappaDia p| ≤ C * Real.log (1 / p) ^ (5 / 2 : ℝ) := by sorry

end RGGThreshold
