-- Prove2me | Theorems.hex_4a.hex_ad.Thm_Kyprianou_Ch08_StageB_p2m88_halfline_occupation_set_identity
-- name    : Kyprianou.Ch08.StageB.p2m88_halfline_occupation_set_identity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-23T20:58:03.254308+00:00
-- url     : https://prove2.me/theorems/4aad22a8-72cb-4d87-ad5e-e7a70112d4c8
-- title:
--   8.8: killed half-line occupation identity on measurable sets
-- statement:
--   Core half-line resolvent density identity; obtain as the upper-barrier limit of 8.7, with stopping monotonicity and scale-ratio asymptotics kept explicit.
-- source:
--   Kyprianou (2006), Chapter 8, source results 8.7–8.9.

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

/-- 8.8: killed half-line occupation identity on measurable sets. -/
theorem p2m88_halfline_occupation_set_identity :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    HasSourceScaleFamily ψ W →
    ∀ (q x : ℝ), 0 ≤ q → 0 ≤ x →
      ∀ (A : Set ℝ), MeasurableSet A →
        ((volume.restrict (Set.Ici 0)).withDensity
      (fun y : ℝ => ENNReal.ofReal
        (killedHalflineDensity ψ q (W q) x y))) A =
      ∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
          P {ω | (t : WithTop ℝ≥0) <
            tauMinus (shifted D.X x) 0 ω ∧
            shifted D.X x t ω ∈ A} ∂positiveTimeLebesgue := by
  sorry

end Kyprianou.Ch08.StageB
