-- Prove2me | Theorems.hex_7c.hex_b4.Thm_Kyprianou_Ch06_vectorExponentialClockConvolutionRoots
-- name    : Kyprianou.Ch06.vectorExponentialClockConvolutionRoots
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:32:45.69525+00:00
-- url     : https://prove2.me/theorems/7cb4d227-fe39-4285-b385-323942fad6c3
-- title:
--   Joint exponential clock convolution roots
-- statement:
--   The joint time-position law has probability convolution roots, via independent gamma clocks.
-- source:
--   Kyprianou (2006), Lemma 6.17

import Definitions.hex_b8.hex_3b.Def_Kyprianou_Ch06_VectorLevyProcess
import Definitions.hex_85.hex_3c.Def_Kyprianou_Ch06_TimePositionCharFun
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem vectorExponentialClockConvolutionRoots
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
    (∀ n : Nat, 0 < n →
      ∃ nu : Measure (NNReal × (Fin d → Real)),
        IsProbabilityMeasure nu ∧
        ∀ (vartheta : Real) (theta : Fin d → Real),
          TimePositionCharFun d mu vartheta theta =
            (TimePositionCharFun d nu vartheta theta) ^ n) := by
  sorry

end Kyprianou.Ch06
