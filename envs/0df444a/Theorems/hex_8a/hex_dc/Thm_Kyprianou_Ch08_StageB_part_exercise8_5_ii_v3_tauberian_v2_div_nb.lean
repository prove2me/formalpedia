-- Prove2me | Theorems.hex_8a.hex_dc.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_tauberian_v2_div_nb
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_div_nb
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T19:19:17.313867+00:00
-- url     : https://prove2.me/theorems/8adc3849-7c25-5726-9f61-45cd5b647c90
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: doubling divergence input, unbounded variation without Gaussian part
-- statement:
--   Site input for the doubling Tauberian step at the unbounded-variation, zero-Gaussian site of Exercise 8.5(ii) v3: with $\Phi(\beta) = \beta^2 (\psi(\beta) - q)^{-1} - \beta W^{(q)}(0)$ (and $W^{(q)}(0) = 0$ here), $\Phi(2\beta) - 4e^{-4}\Phi(\beta) \to +\infty$. The point is the exponent doubling bound $\psi(2\beta) \le 21\psi(\beta)$ eventually, from the Levy-Khintchine triplet identity and the pointwise bound $e^{-2t} - 1 + 2t \le 20(e^{-t} - 1 + t)$ on the small-jump part. Feeds part_exercise8_5_ii_v3 via part_exercise8_5_ii_v3_tauberian_v2_div.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood) for scale functions, repair R1 bypassing the falsified divergent case.

import Mathlib
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_tauberian_v2_div_nb :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ q : ℝ, 0 ≤ q →
      ¬ HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure →
      D.gaussianCoefficient = 0 →
      Tendsto (fun β : ℝ => ((2 * β) ^ 2 * (ψ (2 * β) - q)⁻¹ - (2 * β) * W q 0)
        - 4 * Real.exp (-4) * (β ^ 2 * (ψ β - q)⁻¹ - β * W q 0)) atTop atTop := by
  sorry

end Kyprianou.Ch08.StageB
