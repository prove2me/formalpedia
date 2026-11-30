-- Prove2me | Theorems.hex_5e.hex_58.Thm_Kyprianou_Ch04_exercise45PhysicalWindowIntegrableV1
-- name    : Kyprianou.Ch04.exercise45PhysicalWindowIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:36:27.766824+00:00
-- url     : https://prove2.me/theorems/5e580493-10dc-4ca6-a566-6111eb436b0b
-- title:
--   Physical mark integrability on windows separated from zero
-- statement:
--   Physical mark integrability on windows separated from zero
-- source:
--   Kyprianou Exercise 4.5 original-space reconstruction

import Mathlib
import Definitions.hex_32.hex_aa.Def_Kyprianou_Ch04_Exercise4_5CertificationV3
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Classical
set_option autoImplicit false

/-- The physical mark is pathwise integrable on every window bounded away from zero. -/
theorem Kyprianou.Ch04.exercise45PhysicalWindowIntegrableV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν) (X L : NNReal → Ω → ℝ)
    (hX : IsLevyProcess X P)
    (hL : ∀ᵐ w ∂P, ∀ t : NNReal, 0 < t →
      Tendsto (fun u => X u w) (nhdsWithin t (Iio t)) (nhds (L t w)))
    (hN : ∀ᵐ w ∂P, N.N w = Kyprianou.Ch04.pathJumpMeasure X L w)
    (e : ℝ) (he : 0 < e) :
    ∀ᵐ w ∂P, ∀ T : NNReal, ∀ B : Set ℝ, B ⊆ {x : ℝ | e < |x|} →
      IntegrableOn Prod.snd (Icc (0 : ℝ) (T : ℝ) ×ˢ B)
        (Kyprianou.Ch04.pathJumpMeasure X L w) := by
  sorry
