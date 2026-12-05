-- Prove2me | Theorems.hex_bf.hex_ae.Thm_Kyprianou_Ch09_stageC_result_9_10_expMaximum_nonneg_ae
-- name    : Kyprianou.Ch09.stageC_result_9_10_expMaximum_nonneg_ae
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:42.384683+00:00
-- url     : https://prove2.me/theorems/bfae1464-d66c-552f-a728-abcca5b35b07
-- title:
--   Result 9.10, Tier-1 build L8: the exponential-horizon maximum is nonnegative a.e.
-- statement:
--   Wiring lemma L8 of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9: in the source model, the exponential-horizon maximum $\bar X_{e}$ is nonnegative almost everywhere on the product space. Pathwise, $\bar X_T(\omega)$ is the supremum of the path over a time set that always contains $0$, and $X_0 = 0$ (`IsLevyProcess.start_zero`, part of `SourceModel`), so the supremum is $\ge 0$ — with the unbounded case reading $0$ under the real $\mathrm{sSup}$ convention. This supplies the explicit $Y \ge 0$ hypothesis of the Tier-1 sign node at $Y = \bar X_e$.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_expMaximum_nonneg_ae :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (hX : B1.SourceModel P X F),
    ∀ᵐ pair ∂(P.prod ν), 0 ≤ B1.expMaximum X e pair := by
  sorry

end Kyprianou.Ch09
