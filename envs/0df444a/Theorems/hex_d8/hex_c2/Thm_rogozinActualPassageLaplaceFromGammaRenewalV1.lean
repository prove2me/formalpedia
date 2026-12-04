-- Prove2me | Theorems.hex_d8.hex_c2.Thm_rogozinActualPassageLaplaceFromGammaRenewalV1
-- name    : rogozinActualPassageLaplaceFromGammaRenewalV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:20:16.515614+00:00
-- url     : https://prove2.me/theorems/d8c2aefb-7e38-5453-a551-38beda871361
-- title:
--   Laplace transform of the actual strict passage height from the Gamma renewal density
-- statement:
--   Map the finite strict-passage event to its attained height. The exact actual weighted passage identity and Gamma renewal density evaluate its positive Laplace transform, which is finite.
-- source:
--   Kyprianou (2006), Chapter 7, Exercises 7.4 and 7.7

import Theorems.hex_e1.hex_74.Thm_actualLadderWeightedStrictUpperEntranceAtZeroRateV1
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_ef.hex_16.Def_Kyprianou_Ch07_StableTwoSidedExitObservables
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
open MeasureTheory Set Filter Kyprianou.Ch07 Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem rogozinActualPassageLaplaceFromGammaRenewalV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : NNReal → Ω → ℝ)
    (F : NNReal → MeasurableSpace Ω) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (φ : ℝ → ℝ)
    (hTime : ∀ t : NNReal, ∀ b : ℝ, 0 ≤ b →
      (∫ w, let u := inverseLocalTime L t w
        if u = ⊤ then 0 else Real.exp (-b*runningMaximum X (u.untopD 0) w) ∂P) =
        Real.exp (-(t:ℝ)*φ b))
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B → U B = ∫⁻ s : ℝ in Ici 0,
      P {w | let t := inverseLocalTime L s.toNNReal w
        t ≠ ⊤ ∧ runningMaximum X (t.untopD 0) w ∈ B} ∂volume)
    (a C p : ℝ) (ha : 0 < a) (hC : 0 < C) (hp : 0 < p)
    (hφ : ∀ b : ℝ, 0 < b → φ b = C*b^p)
    (hUDensity : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ y : ℝ in B ∩ Ioi 0, ENNReal.ofReal (C⁻¹ * y^(p-1) / Real.Gamma p))
    (hY : Measurable (fun w => X ((firstEntranceTime X 0 (Ioi a) w).untopD 0) w)) :
    let T := firstEntranceTime X 0 (Ioi a)
    let Y := fun w => X ((T w).untopD 0) w
    let ν := (P.restrict {w | T w ≠ ⊤}).map Y
    (∀ b : ℝ, 0 < b → (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂ν) < ⊤) ∧
    (∀ b : ℝ, 0 < b → (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂ν) =
      ENNReal.ofReal (b^p / Real.Gamma p) *
      (∫⁻ y in Ioi a, ENNReal.ofReal (y^(p-1)*Real.exp (-b*y)))) := by sorry
