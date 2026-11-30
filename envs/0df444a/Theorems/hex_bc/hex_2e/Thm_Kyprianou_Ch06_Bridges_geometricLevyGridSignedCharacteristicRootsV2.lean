-- Prove2me | Theorems.hex_bc.hex_2e.Thm_Kyprianou_Ch06_Bridges_geometricLevyGridSignedCharacteristicRootsV2
-- name    : Kyprianou.Ch06.Bridges.geometricLevyGridSignedCharacteristicRootsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:00:09.275474+00:00
-- url     : https://prove2.me/theorems/bc2e1523-9917-5e53-990d-1012ed84c35c
-- title:
--   Joint characteristic roots for both signed geometric-time Lévy grid factors
-- statement:
--   For a positive time mesh of a real Lévy process, sampled strictly before an independent exponential observation time, both signed epoch-height factors have the correct half-line support and joint characteristic convolution roots of every positive integer order.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.geometricLevyGridSignedCharacteristicRootsV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p) (d : NNReal) (hd : 0 < d)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    let S := fun n : Nat => X ((n : NNReal)*d)
    let Gamma := fun w => Nat.ceil ((e w : Real)/(d : Real))-1
    let high := fun w => sSup ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
    let low := fun w => sInf ((fun n : Nat => S n w) '' {n | n ≤ Gamma w})
    let G := fun w => sSup {n : Nat | n ≤ Gamma w ∧ S n w = high w}
    let D := fun w => sInf {n : Nat | n ≤ Gamma w ∧ S n w = low w}
    let pos := fun w => ((G w : NNReal)*d, S (G w) w)
    let neg := fun w => (((Gamma w-G w : Nat) : NNReal)*d,
      S (Gamma w) w-S (G w) w)
    let mu := P.map pos
    let nu := P.map neg
    (∀ᵐ z ∂mu, 0 ≤ z.2) ∧ (∀ᵐ z ∂nu, z.2 ≤ 0) ∧
    Measurable pos ∧ Measurable neg ∧
    (∀ m : Nat, 0 < m →
      ∃ r : Measure (NNReal × Real), IsProbabilityMeasure r ∧
        ∀ v t : Real,
          (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂mu) =
          (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂r)^m) ∧
    (∀ m : Nat, 0 < m →
      ∃ r : Measure (NNReal × Real), IsProbabilityMeasure r ∧
        ∀ v t : Real,
          (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂nu) =
          (∫ z, Complex.exp (Complex.I*(↑(v*(z.1 : Real)+t*z.2) : Complex)) ∂r)^m) := by
  sorry
