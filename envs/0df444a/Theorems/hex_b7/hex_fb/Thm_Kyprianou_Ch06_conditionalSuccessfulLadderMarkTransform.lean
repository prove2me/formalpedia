-- Prove2me | Theorems.hex_b7.hex_fb.Thm_Kyprianou_Ch06_conditionalSuccessfulLadderMarkTransform
-- name    : Kyprianou.Ch06.conditionalSuccessfulLadderMarkTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:34:59.415377+00:00
-- url     : https://prove2.me/theorems/b7fb265a-1b6d-47b9-9cd7-160d49d9a32f
-- title:
--   Conditional successful first ladder mark transform
-- statement:
--   Normalise the restricted pushforward measure of the successful first ladder mark, partition over finite epochs, and use geometric survival weighting to obtain its defective transform.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Complex.Exponential
open MeasureTheory Set Filter Function Classical
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem conditionalSuccessfulLadderMarkTransform {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat) (N : Omega → WithTop Nat)
    (q : Real) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hS : ∀ n, Measurable (S n)) (hG : Measurable Gamma) (hN : Measurable N)
    (hAtom : ∀ (k : Nat) (A : Set (Nat × Real)), MeasurableSet A →
      P {w | k≤Gamma w ∧ N w=(k:WithTop Nat) ∧ (k,S k w)∈A} =
        ENNReal.ofReal (q^k)*P {w | N w=(k:WithTop Nat) ∧ (k,S k w)∈A})
    (r : ENNReal) (hr : 0<r) (hr1 : r<1)
    (hMass : P {w | N w≠⊤ ∧ (N w).untopD 0≤Gamma w} = 1-r) :
    ∃ mu : Measure (Nat × Real), IsProbabilityMeasure mu ∧
      (∀ A : Set (Nat × Real), MeasurableSet A →
        mu A=P {w | N w≠⊤ ∧ (N w).untopD 0≤Gamma w ∧
          ((N w).untopD 0,S ((N w).untopD 0) w)∈A}/(1-r)) ∧
      (∀ s theta : Real, 0<s → s≤1 →
        (↑(1-r).toReal : Complex)*(∫ z, (s:Complex)^z.1*
          Complex.exp (Complex.I*(↑(theta*z.2):Complex)) ∂mu) =
        ∫ w, if N w=⊤ then 0 else
          (↑((q*s)^(N w).untopD 0):Complex)*
          Complex.exp (Complex.I*(↑(theta*S ((N w).untopD 0) w):Complex)) ∂P) := by
  sorry
end Kyprianou.Ch06
