-- Prove2me | Theorems.hex_59.hex_7e.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_pathSupAt_le_of_forall
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_pathSupAt_le_of_forall
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T12:46:00.19021+00:00
-- url     : https://prove2.me/theorems/597ea356-3bb0-564a-bae4-d4d8512d8c59
-- title:
--   Result 9.10, ladder build B2: a pointwise bound bounds the pathwise supremum
-- statement:
--   Base node B2 of the ladder build (route R2) behind Theorem 9.10 of Kyprianou (2006), Chapter 9: the least-upper-bound direction for the source definition `pathSupAt`. If every value $X_s(\omega)$ with $s \le T$ is at most $c$, then the pathwise supremum $\bar X_T(\omega)$ is at most $c$. The proof is `csSup_le`: the image set is nonempty because the time set always contains $0$ (as $(0 : \mathrm{WithTop}\,\mathbb{R}_{\ge 0}) \le T$ for every $T$), and every element of the image is at most $c$ by hypothesis. No boundedness side condition is needed, since the hypothesis itself bounds the image. (The companion monotonicity of `pathSupAt` in $T$ is deliberately not stated: under Lean's `sSup` convention for unbounded sets it is false pathwise.) This is the bounding lemma the ladder build uses whenever a height or a supremum is dominated pathwise.
-- source:
--   Definition of pathSupAt in Def_Kyprianou_Ch09_SourceCore; base node B2 of the R2 ladder build in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10_whBernsteinMoments_rep (Kyprianou 2006, Ch. 9, Thm 9.10), 2026-12-03.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_pathSupAt_le_of_forall :
  ∀ {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (T : WithTop ℝ≥0) (ω : Ω) (c : ℝ),
    (∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ T → X s ω ≤ c) →
    B1.pathSupAt X T ω ≤ c := by
  sorry

end Kyprianou.Ch09
