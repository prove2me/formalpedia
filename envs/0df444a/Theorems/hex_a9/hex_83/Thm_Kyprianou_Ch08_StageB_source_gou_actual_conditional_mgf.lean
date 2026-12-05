-- Prove2me | Theorems.hex_a9.hex_83.Thm_Kyprianou_Ch08_StageB_source_gou_actual_conditional_mgf
-- name    : Kyprianou.Ch08.StageB.source_gou_actual_conditional_mgf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:32:08.43027+00:00
-- url     : https://prove2.me/theorems/a9831b80-c1cd-5346-b03f-8bf0a2cb01d8
-- title:
--   Actual conditional exponential moment for the generalized OU path
-- statement:
--   The actual generalized OU path has finite positive exponential moments. The exponential integral on any event measurable at the earlier deterministic time is the preceding-state exponential integral times the exponential of the difference of Lévy Laplace primitives.
-- source:
--   Kyprianou (2006), Chapter 8, Theorem 8.12, actual conditional transition transform.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_actual_conditional_mgf {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (M : GOUInput Ω P) (ψ : ℝ → ℝ) (y : ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P M.driver) ψ)
    (hLog : GOUHasLogJumpIntegrability M.driver.triplet.levyMeasure) :
    (∀ (t : ℝ≥0) (v : ℝ), 0 < v →
      Integrable (fun w => Real.exp (v*GOUPath M y t w)) P) ∧
    (∀ (s t : ℝ≥0), s ≤ t →
      ∀ (B : Set Ω), MeasurableSet[M.filtration s] B →
      ∀ v : ℝ, 0 < v →
        let r := M.meanReversion
        let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
        let A := fun z : ℝ => (1/r) * (∫ u in (0 : ℝ)..z, ψ u/u)
        (∫ w in B, Real.exp (v*GOUPath M y t w) ∂P) =
          Real.exp (A v-A (c*v)) *
            ∫ w in B, Real.exp ((c*v)*GOUPath M y s w) ∂P) := by sorry
