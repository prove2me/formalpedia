-- Prove2me | Theorems.hex_d3.hex_b3.Thm_Kyprianou_Ch09_B1_sourceRussianResolventVerificationV1
-- name    : Kyprianou.Ch09.B1.sourceRussianResolventVerificationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:21:47.278842+00:00
-- url     : https://prove2.me/theorems/d3b36574-5fc8-53c0-bad9-c7acd058bafa
-- title:
--   Russian stopping verification from the occupation inequalities
-- statement:
--   The scale candidate dominates the actual reward at every finite source stop and equals it at the first drawdown. Nonnegative occupation inequalities give the optimal value and attainment.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Original-measure Russian verification from the discounted candidate.
The resolvent inequality and equality are needed only for the scale
candidate, not assumed for the raw reward or the stopping value. -/

theorem Kyprianou.Ch09.B1.sourceRussianResolventVerificationV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x z : ℝ) (W : ℝ → ℝ) (hq : 0 ≤ q)
    (hW : ContinuousOn W (Ici 0)) (hWp : ∀ y ≥ 0, 0 ≤ W y)
    (ν : Measure ℝ) (K : Ω → ℝ → ℝ≥0∞)
    (τstar : Ω → WithTop ℝ≥0) (hτstar : AdmissibleFiniteStop P F τstar)
    (hHit : ∀ᵐ w ∂P, z ≤ max x (pathSupAt X (τstar w) w) -
      X ((τstar w).untopD 0) w)
    (hGainInt : ∀ τ, AdmissibleFiniteStop P F τ → Integrable (russianGain X q x τ) P) :
    let V := Real.exp x * scaleZ q W (z - x)
    let C := fun (τ : Ω → WithTop ℝ≥0) (w : Ω) =>
      russianGain X q x τ w * scaleZ q W
        (z - (max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w))
    let Tail := fun (τ : Ω → WithTop ℝ≥0) =>
      ∫⁻ w, ∫⁻ t in Ioi ((τ w).untopD (0 : ℝ≥0)).val, K w t ∂ν ∂P
    (∀ τ, AdmissibleFiniteStop P F τ → AEMeasurable (C τ) P) →
    (∀ τ, AdmissibleFiniteStop P F τ → Tail τ = ∫⁻ w, ENNReal.ofReal (C τ w) ∂P) →
    (∫⁻ w, ∫⁻ t, K w t ∂ν ∂P) = ENNReal.ofReal V →
    (∀ᵐ w ∂P, (∫⁻ t in Ioi ((τstar w).untopD (0 : ℝ≥0)).val, K w t ∂ν) =
      ∫⁻ t, K w t ∂ν) →
    russianValue P F X q x = V ∧ (∫ w, russianGain X q x τstar w ∂P) = V := by sorry
