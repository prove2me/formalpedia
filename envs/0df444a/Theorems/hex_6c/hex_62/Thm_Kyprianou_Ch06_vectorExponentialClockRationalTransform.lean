-- Prove2me | Theorems.hex_6c.hex_62.Thm_Kyprianou_Ch06_vectorExponentialClockRationalTransform
-- name    : Kyprianou.Ch06.vectorExponentialClockRationalTransform
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:32:26.436715+00:00
-- url     : https://prove2.me/theorems/6c62a46b-6df9-595f-a7a0-6d280230f8b2
-- title:
--   Joint exponential clock rational transform
-- statement:
--   Independent exponential observation yields the joint time-position rational characteristic function.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Definitions.hex_b8.hex_3b.Def_Kyprianou_Ch06_VectorLevyProcess
import Definitions.hex_85.hex_3c.Def_Kyprianou_Ch06_TimePositionCharFun
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem vectorExponentialClockRationalTransform
    {Omega : Type} [MeasurableSpace Omega]
    (d : Nat) (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → (Fin d → Real))
    (e : Omega → NNReal) (p : Real)
    (psi : (Fin d → Real) → Complex)
    (hp : 0 < p)
    (hX : IsVectorLevyProcess d P X)
    (hExp : ∀ t : NNReal,
      P {omega | t < e omega} =
        ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hExpIndependent :
      ∀ (k : Nat) (times : Fin k → NNReal)
        (A : Fin k → Set (Fin d → Real)) (B : Set NNReal),
        (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        P {omega | e omega ∈ B ∧
          (∀ i : Fin k, X (times i) omega ∈ A i)} =
          P {omega | e omega ∈ B} *
          P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hPsi : ∀ (t : NNReal) (theta : Fin d → Real),
      (∫ omega,
        Complex.exp (Complex.I *
          (↑(∑ i : Fin d, theta i * X t omega i) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (hJointMeas : Measurable
      (fun omega => (e omega, X (e omega) omega))) :
    let mu : Measure (NNReal × (Fin d → Real)) :=
      Measure.map (fun omega => (e omega, X (e omega) omega)) P
    (∀ (vartheta : Real) (theta : Fin d → Real),
      TimePositionCharFun d mu vartheta theta =
        (↑p : Complex) /
          ((↑p : Complex) -
            Complex.I * (↑vartheta : Complex) + psi theta)) := by
  sorry

end Kyprianou.Ch06
