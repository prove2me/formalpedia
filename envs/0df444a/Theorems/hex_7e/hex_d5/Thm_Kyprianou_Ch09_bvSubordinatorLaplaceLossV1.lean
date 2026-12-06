-- Prove2me | Theorems.hex_7e.hex_d5.Thm_Kyprianou_Ch09_bvSubordinatorLaplaceLossV1
-- name    : Kyprianou.Ch09.bvSubordinatorLaplaceLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:26:47.889984+00:00
-- url     : https://prove2.me/theorems/7ed5b640-db6c-54b8-8c52-f3a4cbe8dee2
-- title:
--   Laplace loss of the actual bounded-variation claims process
-- statement:
--   The source drift-minus-claims identity and actual Laplace exponent give the Laplace transform of the increasing claims component without assuming it has finite mean.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.bvSubordinatorLaplaceLossV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (Jm : Measure ℝ)
    (hBV : Kyprianou.Ch09.B1.IsBVNegativeLevy P X ψ d S Jm) :
    let J := fun θ : ℝ => ∫ y in Ioi (0 : ℝ), 1 - Real.exp (-θ * y) ∂Jm
    (∀ t : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ S t ω) ∧
    (∀ θ : ℝ, 0 ≤ θ → ∀ t : ℝ≥0,
      Integrable (fun ω => Real.exp (-(θ * S t ω))) P ∧
      (∫ ω, Real.exp (-(θ * S t ω)) ∂P) = Real.exp (-(t : ℝ) * J θ)) := by sorry
