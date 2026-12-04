-- Prove2me | Theorems.hex_b1.hex_f5.Thm_Kyprianou_Ch07_smoothedIidWalkAbelDivergenceExcludesBoundaryIntegrabilityV1
-- name    : Kyprianou.Ch07.smoothedIidWalkAbelDivergenceExcludesBoundaryIntegrabilityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:28:50.966966+00:00
-- url     : https://prove2.me/theorems/b1f5fdd2-2bee-5820-b169-4c7617949e03
-- title:
--   Kyprianou.Ch07.smoothedIidWalkAbelDivergenceExcludesBoundaryIntegrabilityV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.smoothedIidWalkAbelDivergenceExcludesBoundaryIntegrabilityV1 from oversized parent candidate 6f3ff2ddef55ad2639207a540213cd99a7cc04dd9b1bb59a8d5f1f23367483b3.
-- source:
--   candidate-decomposition:d0afbb73-651c-58f8-a405-3d8153c03ad4:6f3ff2ddef55ad2639207a540213cd99a7cc04dd9b1bb59a8d5f1f23367483b3

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.smoothedIidWalkAbelDivergenceExcludesBoundaryIntegrabilityV1
    (N : Measure ℝ) [IsProbabilityMeasure N]
    (hgap : ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ θ : ℝ, η ≤ |θ| → ‖charFun N θ‖ ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (r : ℕ → ℝ) (hr : ∀ n, 1/2 ≤ r n ∧ r n < 1)
    (hrt : Tendsto r atTop (𝓝 1))
    (hD : Tendsto (fun n => ∫ θ in Icc (-δ) δ,
      (δ-|θ|)*((1-(r n:ℂ)*charFun N θ)⁻¹).re) atTop atTop) :
    ¬ IntegrableOn (fun θ => ((1-charFun N θ)⁻¹).re) (Ioo (-δ) δ) volume := by sorry
