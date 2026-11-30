-- Prove2me | Theorems.hex_d0.hex_51.Thm_Kyprianou_Ch06_Bridges_exponentialClockJointCharacteristicV2
-- name    : Kyprianou.Ch06.Bridges.exponentialClockJointCharacteristicV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:41:46.362168+00:00
-- url     : https://prove2.me/theorems/d051473b-02e6-5bf5-bd23-efded3e1bcf3
-- title:
--   Joint exponential-time Lévy characteristic transform
-- statement:
--   Use strict predecessor grids and independent exponential-horizon continuity to pass from countably sampled characteristic integration to the endpoint by bounded convergence. Apply the exponential law and complex Laplace transform.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Joint characteristic transform of a real Lévy process and its
independent exponential observation time. -/
theorem Kyprianou.Ch06.Bridges.exponentialClockJointCharacteristicV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p * (t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (v theta : Real) (psi : Complex)
    (hPsi : ∀ t : NNReal, (∫ w, Complex.exp
      (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
      Complex.exp (-(↑(t : Real) : Complex) * psi)) :
    (∫ w, Complex.exp (Complex.I *
      (↑(v * (e w : Real) + theta * X (e w) w) : Complex)) ∂P) =
    (p : Complex) / ((p : Complex) - Complex.I * (v : Complex) + psi) := by
  sorry
