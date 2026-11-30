-- Prove2me | Theorems.hex_ba.hex_97.Thm_Kyprianou_Ch06_atomlessWalkSplitAndPositiveLog
-- name    : Kyprianou.Ch06.atomlessWalkSplitAndPositiveLog
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:18:36.933856+00:00
-- url     : https://prove2.me/theorems/ba973370-c68b-4ba7-9750-de43a5531430
-- title:
--   Atomless maximum split and positive Spitzer logarithm
-- statement:
--   Use the almost-sure absence of ties to transfer the first-maximum split and strict positive logarithmic factor to the last maximum, and distribute the indicator integral.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Theorems.hex_1b.hex_6f.Thm_Kyprianou_Ch06_geometricWalkFirstMaximumSplit
import Theorems.hex_85.hex_54.Thm_Kyprianou_Ch06_geometricWalkStrictWeakSignedLogAndRoots
import Theorems.hex_f1.hex_67.Thm_Kyprianou_Ch06_geometricWalkSelectorsMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
open MeasureTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem atomlessWalkSplitAndPositiveLog
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    (∀ x : Real, P {omega | S 1 omega = x} = 0) →
    (∀ A B : Set (Nat × Real),
      MeasurableSet A → MeasurableSet B →
      P {omega | (G omega, S (G omega) omega) ∈ A ∧
        (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B} =
        P {omega | (G omega, S (G omega) omega) ∈ A} *
        P {omega | (Gamma omega - G omega,
          S (Gamma omega) omega - S (G omega) omega) ∈ B}) ∧
    (∀ A : Set (Nat × Real), MeasurableSet A →
      P {omega | (Gamma omega - G omega,
        S (Gamma omega) omega - S (G omega) omega) ∈ A} =
      P {omega | (D omega, S (D omega) omega) ∈ A}) ∧
    -- (iv) Spitzer's positive-side factor, including s=1
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega,
        (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I *
            (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (↑(P {omega | 0 < S (n + 1) omega}).toReal : Complex) -
          (↑(q ^ (n + 1) * s ^ (n + 1) /
            (n + 1 : Real)) : Complex) *
            (∫ omega,
              if 0 < S (n + 1) omega then
                Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
              else (0 : Complex) ∂P)))) := by
  sorry
end Kyprianou.Ch06
