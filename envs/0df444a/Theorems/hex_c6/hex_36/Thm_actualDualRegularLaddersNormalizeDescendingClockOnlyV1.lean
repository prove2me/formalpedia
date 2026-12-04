-- Prove2me | Theorems.hex_c6.hex_36.Thm_actualDualRegularLaddersNormalizeDescendingClockOnlyV1
-- name    : actualDualRegularLaddersNormalizeDescendingClockOnlyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:01:55.851447+00:00
-- url     : https://prove2.me/theorems/c6364392-94eb-57e2-a548-bebc7e9483c1
-- title:
--   Normalize actual dual ladder laws without changing the ascending clock
-- statement:
--   For a non-compound-Poisson real Lévy process with supplied admissible dual ladder clocks and complex ladder laws, suppose the descending clock is regular and the unit ladder time coefficients of both laws are positive. Scaling only the descending clock gives another admissible clock, its actual complex exponent is divided by the scale, and the ascending and rescaled descending boundary factors multiply to the original characteristic exponent.
-- source:
--   Kyprianou (2006), Theorem 6.16 and the normalization in Theorem 7.8, with the ascending clock held fixed.

import Theorems.hex_8a.hex_f0.Thm_regularAdmissibleMaximumClockPositiveRescaleV1
import Theorems.hex_30.hex_c7.Thm_unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualDualRegularLaddersNormalizeDescendingClockOnlyV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (Lup Ldown : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hLU : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLD : IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) Ldown)
    (hRegD : IsRegularFor P (fun s w => -X s w) 0 (Ici 0))
    (Ψ : ℝ → ℂ) (ku kd : ℂ → ℂ → ℂ)
    (hΨ : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * Ψ theta))
    (hKU : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*ku a b))
    (hKD : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kd a b))
    (hHolU : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (ku a) {b : ℂ | 0 < b.re})
    (hHolD : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kd a) {b : ℂ | 0 < b.re})
    (hConU : ContinuousOn (fun ab : ℂ × ℂ => ku ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConD : ContinuousOn (fun ab : ℂ × ℂ => kd ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hPosU : 0 < (ku 1 0).re) (hPosD : 0 < (kd 1 0).re) :
    ∃ (c : NNReal), 0 < c ∧
      let L' := fun t w => c * Ldown t w
      let k' := fun a b => kd a b / ((c:ℝ):ℂ)
      IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) L' ∧
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L' r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*k' a b)) ∧
      (∀ θ : ℝ, ku 0 (-Complex.I*(θ:ℂ)) * k' 0 (Complex.I*(θ:ℂ)) = Ψ θ) := by
  sorry
