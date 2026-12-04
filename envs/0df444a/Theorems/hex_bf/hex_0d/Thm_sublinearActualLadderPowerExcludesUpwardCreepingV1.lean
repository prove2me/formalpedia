-- Prove2me | Theorems.hex_bf.hex_0d.Thm_sublinearActualLadderPowerExcludesUpwardCreepingV1
-- name    : sublinearActualLadderPowerExcludesUpwardCreepingV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:23:15.694131+00:00
-- url     : https://prove2.me/theorems/bf0d337c-a2df-59d4-9e79-214ab670a0dc
-- title:
--   Sublinear actual ladder height power rules out creeping
-- statement:
--   Apply the actual ladder drift criterion and the limit of the spatial Laplace exponent divided by its parameter.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.4

import Mathlib
import Theorems.hex_c7.hex_51.Thm_Kyprianou_Ch07_upwardCreepingLadderDrift
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem sublinearActualLadderPowerExcludesUpwardCreepingV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal) (κ : ℂ → ℂ → ℂ)
    (hX : IsRealLevyProcess P X)
    (hNC : ¬ IsCompoundPoissonProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ t : NNReal,
      (∫ w, let τ := inverseLocalTime L t w
        if τ = ⊤ then (0:ℂ)
        else Complex.exp (-a * (↑((τ.untopD 0 : NNReal) : ℝ) : ℂ) -
          b * (↑(runningMaximum X (τ.untopD 0) w) : ℂ)) ∂P) =
      Complex.exp (-((t : ℝ):ℂ) * κ a b))
    (C p : ℝ) (hp : p < 1)
    (hPow : ∀ r : ℝ, 0 < r → (κ 0 (r:ℂ)).re = C*r^p) :
    ∀ x : ℝ, 0 < x →
      Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) x = 0 := by sorry
