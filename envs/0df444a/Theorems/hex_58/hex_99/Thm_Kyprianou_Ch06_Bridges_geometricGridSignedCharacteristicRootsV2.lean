-- Prove2me | Theorems.hex_58.hex_99.Thm_Kyprianou_Ch06_Bridges_geometricGridSignedCharacteristicRootsV2
-- name    : Kyprianou.Ch06.Bridges.geometricGridSignedCharacteristicRootsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:59:18.699184+00:00
-- url     : https://prove2.me/theorems/5899d26e-dd42-4987-8e8b-bc0c7346ea95
-- title:
--   Signed geometric-grid factors have joint characteristic convolution roots
-- statement:
--   For a real Lévy process observed on a fixed positive mesh strictly before an independent exponential horizon, both the last maximum and first minimum epoch-height pairs have joint characteristic convolution roots of every positive integer order.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.geometricGridSignedCharacteristicRootsV2 {Omega : Type} [MeasurableSpace Omega]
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
    let rev := fun w => ((D w : NNReal)*d, S (D w) w)
    Measurable pos ∧ Measurable rev ∧
      (∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
        (∫ w, Complex.exp (Complex.I*(↑(v*(pos w).1.val+t*(pos w).2) : Complex)) ∂P) =
        (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m) ∧
      (∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
        (∫ w, Complex.exp (Complex.I*(↑(v*(rev w).1.val+t*(rev w).2) : Complex)) ∂P) =
        (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m) := by
  sorry
