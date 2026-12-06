-- Prove2me | Theorems.hex_aa.hex_b0.Thm_Kyprianou_Ch09_B1_sourceRussianStrictDrawdownFiniteOfBlockV1
-- name    : Kyprianou.Ch09.B1.sourceRussianStrictDrawdownFiniteOfBlockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:04.39626+00:00
-- url     : https://prove2.me/theorems/aab0362e-05c4-56c3-8207-708b9463b5d5
-- title:
--   The strict source drawdown time is finite given a negative block
-- statement:
--   If a single positive-duration block has positive probability of a raw increment below −z, the Chapter 9 strict drawdown clock above z is finite almost surely.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Independent blocks with a positive probability of an increment below
−z force the source strict drawdown clock above z to be finite almost surely. -/

theorem Kyprianou.Ch09.B1.sourceRussianStrictDrawdownFiniteOfBlockV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ)
    (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (x z : ℝ) (Δ : ℝ≥0)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hΔ : 0 < Δ) (hNeg : P {w | X Δ w < -z} ≠ 0) :
    ∀ᵐ w ∂P, firstStrictReflectedAbove X x z w ≠ ⊤ := by sorry
