-- Prove2me | Theorems.hex_cb.hex_a0.Thm_Kyprianou_Ch06_WorkerC_zeroLevyClockInfiniteLifetime
-- name    : Kyprianou.Ch06.WorkerC.zeroLevyClockInfiniteLifetime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:05:40.46724+00:00
-- url     : https://prove2.me/theorems/cba00b60-c19c-5233-9695-cc767cdd7cf2
-- title:
--   The identically zero Lévy process has infinite local-time lifetime
-- statement:
--   For a zero Lévy process every deterministic integer time is a maximum contact. Admissibility and regeneration imply all inverse clock levels are finite and the lifetime is infinite.
-- source:
--   Kyprianou (2006), Theorem 6.10, degenerate zero-process case.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.zeroLevyClockInfiniteLifetime
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    (∀ᵐ w ∂P, ∀ t : NNReal, X t w = 0) →
      (∀ᵐ w ∂P, ∀ t : NNReal, inverseLocalTime L t w ≠ ⊤) ∧
      (∀ᵐ w ∂P, sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) = ⊤) := by
  sorry
