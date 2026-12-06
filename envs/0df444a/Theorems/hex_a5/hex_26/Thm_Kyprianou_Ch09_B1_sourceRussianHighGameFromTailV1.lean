-- Prove2me | Theorems.hex_a5.hex_26.Thm_Kyprianou_Ch09_B1_sourceRussianHighGameFromTailV1
-- name    : Kyprianou.Ch09.B1.sourceRussianHighGameFromTailV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T21:21:54.318481+00:00
-- url     : https://prove2.me/theorems/a526e2cc-bd72-53b5-968f-4d03ef9455a7
-- title:
--   The high-penalty saddle from the Russian occupation comparison
-- statement:
--   At the finite minimum of the optimal Russian holder stop and any writer stop, no positive occupation has been lost. Under the premium bound, cancellation pays at least the discounted continuation value, and the candidate is the exact high-penalty game value.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Theorems.hex_27.hex_15.Thm_Kyprianou_Ch09_B1_sourceRussianGameSettlementAndOrderV1
import Theorems.hex_3e.hex_0c.Thm_Kyprianou_Ch09_B1_sourceRussianGamePremiumAndAllStopsV1
import Mathlib.Probability.Process.Stopping
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- In the high-penalty regime, the finite minimum of the Russian optimal
holder time and any writer time is before all of the positive occupation.
Cancellation pays at least the discounted continuation value. -/

theorem Kyprianou.Ch09.B1.sourceRussianHighGameFromTailV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x z δ : ℝ) (W : ℝ → ℝ)
    (hq : 0 ≤ q) (hδ : 0 ≤ δ) (hWc : ContinuousOn W (Ici 0))
    (hWp : ∀ y ≥ 0, 0 ≤ W y)
    (hPrem : ∀ y ≥ 0, Real.exp y * scaleZ q W (z-y) ≤ Real.exp y + δ)
    (hGood : ∀ᵐ w ∂P, ∀ t, BddAbove ((fun u => X u w) '' Icc 0 t))
    (τs : Ω → WithTop ℝ≥0) (hτs : AdmissibleFiniteStop P F τs)
    (hHit : ∀ᵐ w ∂P, z ≤ max x (pathSupAt X (τs w) w) - X ((τs w).untopD 0) w)
    (hI : ∀ τ, AdmissibleStop F τ → Integrable (russianGain X q x τ) P)
    (hM : ∀ τ, AdmissibleFiniteStop P F τ →
      Measurable (fun w => X ((τ w).untopD 0) w)) :
    let v := Real.exp x * scaleZ q W (z-x)
    let C := fun (τ : Ω → WithTop ℝ≥0) (w : Ω) =>
      russianGain X q x τ w * scaleZ q W
        (z - (max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w))
    (∀ τ, AdmissibleFiniteStop P F τ → (∫ w, russianGain X q x τ w ∂P) ≤ v) →
    (∀ τ, AdmissibleFiniteStop P F τ → (∀ᵐ w ∂P, τ w ≤ τs w) →
      Integrable (C τ) P ∧ (∫ w, C τ w ∂P) = v) →
    russianGameValue P F X q x δ = v ∧
      RussianGameSaddle P F X q x δ τs (fun _ => ⊤) := by sorry
