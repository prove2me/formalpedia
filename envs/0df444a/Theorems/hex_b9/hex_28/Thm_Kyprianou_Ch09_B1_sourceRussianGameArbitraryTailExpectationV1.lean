-- Prove2me | Theorems.hex_b9.hex_28.Thm_Kyprianou_Ch09_B1_sourceRussianGameArbitraryTailExpectationV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameArbitraryTailExpectationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T04:55:52.027032+00:00
-- url     : https://prove2.me/theorems/b928ae9b-90d1-5f21-a5c2-708f48bdd005
-- title:
--   Expected tail reward at a general boundary
-- statement:
--   Express the fresh kernel tail by the linear combination of the stopped reward and continuation terms.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- An exponential-clock occupation pays its fresh corrected candidate.
The finite integral bound and exact equality before any positive
occupation follow solely by restriction of the clock measure. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameArbitraryTailExpectationV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (ν : Measure ℝ) (K : Ω → ℝ → ℝ≥0∞) (τs : Ω → WithTop ℝ≥0)
    (hτs : AdmissibleFiniteStop P F τs) (v : ℝ) (hv : 0 ≤ v)
    (C : (Ω → WithTop ℝ≥0) → Ω → ℝ)
    (hC0 : ∀ τ, AdmissibleFiniteStop P F τ → ∀ᵐ w ∂P, 0 ≤ C τ w) :
    let Tail := fun (τ : Ω → WithTop ℝ≥0) =>
      ∫⁻ w, ∫⁻ t in Ioi ((τ w).untopD (0 : ℝ≥0)).val, K w t ∂ν ∂P
    (∀ τ, AdmissibleFiniteStop P F τ → AEMeasurable (C τ) P ∧
      Tail τ = ∫⁻ w, ENNReal.ofReal (C τ w) ∂P) →
    (∫⁻ w, ∫⁻ t, K w t ∂ν ∂P) = ENNReal.ofReal v →
    (∀ᵐ w ∂P, (∫⁻ t in Ioi ((τs w).untopD (0 : ℝ≥0)).val, K w t ∂ν) =
      ∫⁻ t, K w t ∂ν) →
    ∀ τ, AdmissibleFiniteStop P F τ →
      Integrable (C τ) P ∧ (∫ w, C τ w ∂P) ≤ v ∧
        ((∀ᵐ w ∂P, τ w ≤ τs w) → (∫ w, C τ w ∂P) = v) := by sorry
