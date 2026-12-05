-- Prove2me | Theorems.hex_88.hex_0a.Thm_Kyprianou_Ch09_stageC_result_9_10_appell_integrable_moments
-- name    : Kyprianou.Ch09.stageC_result_9_10_appell_integrable_moments
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:35.919595+00:00
-- url     : https://prove2.me/theorems/880aeb72-eb93-5a7e-a307-7cef7c2586fd
-- title:
--   Result 9.10, Tier-1 build L6: an Appell family integrates all moments up to its order
-- statement:
--   Node L6 of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9. An Appell polynomial family of order $n$ for $(\mu, Y)$ already integrates every moment $\mathbb{E}[Y^j]$, $j \le n$: induction on $j$, using that $Q_j$ is monic of degree $j$ (the ladder forces the leading coefficient), the centring clause's integrability of $Q_j \circ Y$, and the induction hypothesis for the lower powers. No moment hypothesis beyond the family itself is needed; in particular $\mathbb{E}[Y] < \infty$ in context, which excludes $\kappa'(0^+) = \infty$ on the consumer side.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_appell_integrable_moments :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hQ : B1.AppellPolynomialFamily μ Y n Q),
    ∀ j : ℕ, j ≤ n → Integrable (fun ω => (Y ω) ^ j) μ := by
  sorry

end Kyprianou.Ch09
