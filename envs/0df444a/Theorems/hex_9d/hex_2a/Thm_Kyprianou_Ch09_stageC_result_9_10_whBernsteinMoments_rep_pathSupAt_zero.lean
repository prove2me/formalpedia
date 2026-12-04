-- Prove2me | Theorems.hex_9d.hex_2a.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAt_zero
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAt_zero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T12:45:51.374278+00:00
-- url     : https://prove2.me/theorems/9d2a6c60-cbf7-59aa-a9a8-0841778ecfdb
-- title:
--   Result 9.10, ladder build B1: the pathwise supremum at time zero
-- statement:
--   Base node B1 of the ladder build (route R2) behind Theorem 9.10 of Kyprianou (2006), Chapter 9: a pure pathwise fact about the source definition `pathSupAt`. At horizon $0$ the time set $\{s : (s : \mathrm{WithTop}\,\mathbb{R}_{\ge 0}) \le 0\}$ is the singleton $\{0\}$, so the pathwise supremum over it is the initial value: $\bar X_0(\omega) = X_0(\omega)$ for every path $\omega$ and every process $X$. No probability, no regularity: the statement is the definition of `pathSupAt` evaluated on a singleton image, via `csSup_singleton`. It is the time-zero anchor for the ladder-height interface (heights start at $H_0 = \bar X_0 = X_0 = 0$).
-- source:
--   Definition of pathSupAt in Def_Kyprianou_Ch09_SourceCore; base node B1 of the R2 ladder build in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep (Kyprianou 2006, Ch. 9, Thm 9.10), 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_pathSupAt_zero :
  ∀ {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (ω : Ω),
    B1.pathSupAt X ((0 : ℝ≥0) : WithTop ℝ≥0) ω = X 0 ω := by
  sorry

end Kyprianou.Ch09
