-- Prove2me | Theorems.hex_96.hex_90.Thm_Kyprianou_Ch06_WorkerC1_rawTripleRegeneration
-- name    : Kyprianou.Ch06.WorkerC1.rawTripleRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:02:15.583719+00:00
-- url     : https://prove2.me/theorems/9690e40a-1b6c-51f4-910c-9e5a5a5ae173
-- title:
--   Measurable raw clock shift implies full stopped triple regeneration
-- statement:
--   If a measurable functional of the original path gives its local-time triple almost surely and agrees with the shifted triple after every finite maximum-contact stopping time, the full local-time regeneration identity follows for the given filtration.
-- source:
--   Kyprianou (2006), Theorem 6.7, regenerative local time construction.

import Theorems.hex_74.hex_ed.Thm_Kyprianou_Ch01_aemeasurableRightContinuousRealRandomTimeEvaluation
import Theorems.hex_42.hex_47.Thm_Kyprianou_Ch06_WorkerC_generalStoppedLevyPathLaw
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06


open ProbabilityTheory Set
open scoped Topology

theorem Kyprianou.Ch06.WorkerC1.rawTripleRegeneration
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega),
      (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k,
          X (s + times i) omega - X s omega ∈ A i)} =
      P B *
        P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (L : NNReal → Omega → NNReal)
    (G : (NNReal → Real) → (NNReal → Real × Real × NNReal))
    (hG : Measurable G)
    (hOriginal : ∀ᵐ w ∂P, OriginalLocalTimeTriple X L w = G (fun u => X u w))
    (hShift : ∀ T : Omega → WithTop NNReal, IsStopTime F T →
      P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
        runningMaximum X ((T w).untopD 0) w} = 0 →
      ∀ᵐ w ∂P, T w ≠ ⊤ →
        ShiftedLocalTimeTriple X L T w =
          G (fun u => X ((T w).untopD 0 + u) w - X ((T w).untopD 0) w)) :
    LocalTimeRegeneration P F X L := by
  sorry
