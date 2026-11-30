-- Prove2me | Theorems.hex_6f.hex_4a.Thm_Kyprianou_Ch06_Bridges_continuousSignedCharacteristicRootsFromUniqueExtremaV2
-- name    : Kyprianou.Ch06.Bridges.continuousSignedCharacteristicRootsFromUniqueExtremaV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:01:18.43903+00:00
-- url     : https://prove2.me/theorems/6f4ac23a-1ed9-5016-9509-c049c885ab1a
-- title:
--   Continuous signed extrema pairs inherit all joint characteristic roots
-- statement:
--   At an independent exponential horizon with unique completed maximum and minimum epochs, the actual continuous epoch-height laws possess all positive integer-order joint characteristic convolution roots.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.continuousSignedCharacteristicRootsFromUniqueExtremaV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e g u : Omega → NNReal) (he : Measurable e)
    (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (hgeom : ∀ᵐ w ∂P,
      0 < e w ∧ g w ≤ e w ∧
      BddAbove ((fun t => X t w) '' Icc 0 (e w)) ∧
      BddAbove ((fun t => -X t w) '' Icc 0 (e w)) ∧
      (∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t) ∧
      ContinuousWithinAt (fun r => X r w) (Iio (e w)) (e w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧
          sSup ((fun t => X t w) '' Icc 0 (e w))-eps < X v w) → r = g w) ∧
      (∀ r : NNReal, r ≤ e w →
        (∀ eps : Real, 0 < eps → ∃ v : NNReal, v ≤ e w ∧
          |(v : Real)-(r : Real)| < eps ∧
          sSup ((fun t => -X t w) '' Icc 0 (e w))-eps < -X v w) → r = u w)) :
    let high := fun w => sSup ((fun t => X t w) '' Icc 0 (e w))
    let low := fun w => -sSup ((fun t => -X t w) '' Icc 0 (e w))
    let pos := fun w => (g w,high w)
    let rev := fun w => (u w,low w)
    (∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂P.map pos) =
      (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m) ∧
    (∀ m : Nat, 0 < m → ∃ nu : ProbabilityMeasure (NNReal × Real), ∀ v t : Real,
      (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂P.map rev) =
      (∫ z, Complex.exp (Complex.I*(↑(v*z.1.val+t*z.2) : Complex)) ∂(nu : Measure (NNReal × Real)))^m) := by
  sorry
