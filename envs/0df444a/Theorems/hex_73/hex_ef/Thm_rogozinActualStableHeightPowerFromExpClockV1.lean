-- Prove2me | Theorems.hex_73.hex_ef.Thm_rogozinActualStableHeightPowerFromExpClockV1
-- name    : rogozinActualStableHeightPowerFromExpClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:15:27.26039+00:00
-- url     : https://prove2.me/theorems/73efbd7a-a3a8-509e-b3d7-bea960879baa
-- title:
--   Actual stable ladder height power from the scaled exponential supremum
-- statement:
--   For a real actual admissible ladder exponent with a power law for the positive time exponent, the stable scaling of the supremum at independent exponential times forces the zero-time-discount height exponent to be its value at one times the power of index alpha rho.
-- source:
--   Kyprianou Chapter 7, Exercises 7.4 and 7.7

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Theorems.hex_09.hex_ca.Thm_Kyprianou_Ch06_expClockSupremumActualLadderRatio
import Mathlib
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem rogozinActualStableHeightPowerFromExpClockV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (expTime : Real → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hExpTimeMeas : ∀ alpha : Real, 0 < alpha → Measurable (expTime alpha))
    (hExpTime : ∀ (alpha : Real), 0 < alpha →
      ∀ t : NNReal,
        P {omega | t < expTime alpha omega} =
          ENNReal.ofReal (Real.exp (-alpha * (t : Real))))
    (hExpIndependent : ∀ alpha : Real, 0 < alpha →
      ∀ (m : Nat) (times : Fin m → NNReal)
        (A : Fin m → Set Real) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | expTime alpha omega ∈ B ∧
          (∀ i : Fin m, X (times i) omega ∈ A i)} =
            P {omega | expTime alpha omega ∈ B} *
            P {omega |
              ∀ i : Fin m, X (times i) omega ∈ A i})
    (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (kappa : ℝ → ℝ → ℝ)
    (hNonSub : ¬ IsSubordinatorProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hK : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b → ∀ t : NNReal,
      (∫ w, let tau := inverseLocalTime L t w
        if tau = ⊤ then (0:ℝ)
        else Real.exp (-a * ((tau.untopD 0 : NNReal):ℝ) -
          b * runningMaximum X (tau.untopD 0) w) ∂P) =
      Real.exp (-(t:ℝ) * kappa a b))
    (alpha rho c : ℝ) (ha : 0 < alpha) (hc : 0 < c)
    (hTimePower : ∀ q : ℝ, 0 < q → kappa q 0 = c*q^rho)
    (hBoundary : ∀ l : ℝ, 0 < l →
      Tendsto (fun q => kappa q l) (𝓝[Ioi (0:ℝ)] 0) (𝓝 (kappa 0 l)))
    (hPositive : ∀ l : ℝ, 0 < l →
      0 < ∫ w, Real.exp (-l * runningMaximum X (expTime 1 w) w) ∂P)
    (hScale : ∀ q l : ℝ, 0 < q → 0 < l →
      (∫ w, Real.exp (-l * runningMaximum X (expTime q w) w) ∂P) =
      ∫ w, Real.exp (-(l*q^(-(1/alpha))) * runningMaximum X (expTime 1 w) w) ∂P) :
    ∀ l : ℝ, 0 < l → kappa 0 l = l^(alpha*rho)*kappa 0 1 := by sorry
