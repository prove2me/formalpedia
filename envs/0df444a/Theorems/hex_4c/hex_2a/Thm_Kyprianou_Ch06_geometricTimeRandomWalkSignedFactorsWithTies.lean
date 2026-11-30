-- Prove2me | Theorems.hex_4c.hex_2a.Thm_Kyprianou_Ch06_geometricTimeRandomWalkSignedFactorsWithTies
-- name    : Kyprianou.Ch06.geometricTimeRandomWalkSignedFactorsWithTies
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T21:14:23.909802+00:00
-- url     : https://prove2.me/theorems/4c2a63fc-52fb-4e8f-bf72-e97ba3a5ceb2
-- title:
--   Geometric-time random walk: both signed factors with ties
-- statement:
--   Independent geometric horizon and measurable iid random-walk increments, with the complete joint transform and infinite divisibility and both complementary first/last maximum-minimum conventions. The corresponding signed Spitzer series, joint independence, reversed residual law and infinite divisibility hold for arbitrary increment laws. Independent reusable route to the strict and weak regularity criteria.
-- source:
--   Kyprianou (2006), Exercises 6.8 and 6.9; discrete strict and weak factorisation.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

/-- Joint geometric-time transform and strict/weak signed factor laws for arbitrary iid increments. -/
theorem geometricTimeRandomWalkSignedFactorsWithTies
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
    Measurable high ∧ Measurable low ∧ Measurable G ∧
    Measurable D ∧ Measurable Gfirst ∧ Measurable Dfirst ∧ Measurable N ∧
    -- (i) Spitzer's geometric-time transform and infinite divisibility
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega,
        (↑(s ^ Gamma omega) : Complex) *
          Complex.exp (Complex.I *
            (↑(theta * S (Gamma omega) omega) : Complex)) ∂P) =
      Complex.exp (-
        ∑' n : Nat,
          ((↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
            (1 - (↑(s ^ (n + 1)) : Complex) *
              (∫ omega,
                Complex.exp (Complex.I *
                  (↑(theta * S (n + 1) omega) : Complex))
                ∂P))))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real),
        IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega,
            (↑(s ^ Gamma omega) : Complex) *
              Complex.exp (Complex.I *
                (↑(theta * S (Gamma omega) omega) : Complex)) ∂P) =
          (∫ z : Nat × Real,
            (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I *
                (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    -- Tie-aware arbitrary increment versions: strict up/weak down and weak up/strict down.
    (∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A ∧
        (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B} =
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A} *
      P {omega | (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B}) ∧
    (Measure.map (fun omega => (Gamma omega - Gfirst omega,
      S (Gamma omega) omega - S (Gfirst omega) omega)) P =
      Measure.map (fun omega => (D omega, S (D omega) omega)) P) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Gfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Gfirst omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if 0 < S (n + 1) omega then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ D omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (D omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if S (n + 1) omega ≤ 0 then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Gfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Gfirst omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ D omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (D omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {omega | (G omega, S (G omega) omega) ∈ A ∧
        (Gamma omega - G omega, S (Gamma omega) omega - S (G omega) omega) ∈ B} =
      P {omega | (G omega, S (G omega) omega) ∈ A} *
      P {omega | (Gamma omega - G omega, S (Gamma omega) omega - S (G omega) omega) ∈ B}) ∧
    (Measure.map (fun omega => (Gamma omega - G omega,
      S (Gamma omega) omega - S (G omega) omega)) P =
      Measure.map (fun omega => (Dfirst omega, S (Dfirst omega) omega)) P) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if 0 ≤ S (n + 1) omega then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ (s theta : Real), 0 < s → s ≤ 1 →
      (∫ omega, (↑(s ^ Dfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Dfirst omega) omega) : Complex)) ∂P) =
      Complex.exp (-∑' n : Nat,
        (↑(q ^ (n + 1) / (n + 1 : Real)) : Complex) *
        (∫ omega, if S (n + 1) omega < 0 then
          1 - (↑(s ^ (n + 1)) : Complex) *
            Complex.exp (Complex.I * (↑(theta * S (n + 1) omega) : Complex))
          else (0 : Complex) ∂P))) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ G omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (G omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) ∧
    (∀ m : Nat, 0 < m →
      ∃ nu : Measure (Nat × Real), IsProbabilityMeasure nu ∧
        ∀ (s theta : Real), 0 < s → s ≤ 1 →
          (∫ omega, (↑(s ^ Dfirst omega) : Complex) *
          Complex.exp (Complex.I * (↑(theta * S (Dfirst omega) omega) : Complex)) ∂P) =
            (∫ z : Nat × Real, (↑(s ^ z.1) : Complex) *
              Complex.exp (Complex.I * (↑(theta * z.2) : Complex)) ∂nu) ^ m) := by
  sorry

end Kyprianou.Ch06
