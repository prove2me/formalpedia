-- Prove2me | Theorems.hex_da.hex_06.Thm_unitResolventDiscountedPointAndIntervalEntranceBoundsV1
-- name    : unitResolventDiscountedPointAndIntervalEntranceBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:17:22.248695+00:00
-- url     : https://prove2.me/theorems/da062546-49ef-5618-8841-73a5a46995fa
-- title:
--   unitResolventDiscountedPointAndIntervalEntranceBoundsV1
-- statement:
--   Automatically extracted helper theorem unitResolventDiscountedPointAndIntervalEntranceBoundsV1 from oversized parent candidate a8b0665811fbad7d025fd2541ddc2e73c15176093fad9b82a710dcfdcf86dc0e.
-- source:
--   candidate-decomposition:f4e1092f-e753-558d-a4df-94303a38f9fb:a8b0665811fbad7d025fd2541ddc2e73c15176093fad9b82a710dcfdcf86dc0e

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Distributions.Exponential
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem unitResolventDiscountedPointAndIntervalEntranceBoundsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hM : ∀ B : Set ℝ, MeasurableSet B → M B =
      ∫⁻ t : ℝ, P {w | X t.toNNReal w ∈ B} ∂expMeasure 1) :
    ∃ (h : ℝ → ℝ≥0∞) (G : ℕ → ℝ → ℝ≥0∞), Measurable h ∧
      (∀ x, (0 < h x) ↔ (0 < P {w | ∃ t : NNReal, 0 < t ∧ X t w = x})) ∧
      (∀ n, Measurable (G n)) ∧ (∀ n x, G n x ≤ 1) ∧
      (∀ x, Tendsto (fun n => G n x) atTop (𝓝 (h x))) ∧
      (∀ r : ℝ, 0 < r → ∀ᵐ x ∂volume,
        h x * M (Icc (-r) r) ≤ M (Icc (x-r) (x+r))) ∧
      (∀ n, ∀ᵐ x ∂volume, let r := ((2:ℝ)^(n+1))⁻¹
        M (Icc (x-r) (x+r)) ≤ G n x * M (Icc (-(2*r)) (2*r))) := by sorry
