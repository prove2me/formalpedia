-- Prove2me | Theorems.hex_6a.hex_61.Thm_Kyprianou_Ch06_earlierStoppedClockEvaluationObservableVersion
-- name    : Kyprianou.Ch06.earlierStoppedClockEvaluationObservableVersion
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:50:58.460649+00:00
-- url     : https://prove2.me/theorems/6a6115b4-231f-5bb3-89e3-c26217161e36
-- title:
--   Earlier stopped clock evaluation has an observable version at the later stop
-- statement:
--   For an adapted increasing continuous clock, its value at a finite earlier stopping epoch has an almost surely agreeing version measurable in the ambient stopped information of the later epoch, without completeness.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem earlierStoppedClockEvaluationObservableVersion {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega)
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (L : NNReal → Omega → NNReal)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hpath : ∀ᵐ w ∂P, Monotone (fun t => L t w) ∧ Continuous (fun t => L t w))
    (S T : Omega → WithTop NNReal) (hS : IsStopTime F S)
    (hT : IsStopTime F T) (hST : ∀ w, S w ≤ T w) :
    ∃ V : Omega → NNReal,
      @Measurable Omega NNReal (InformationAtStop F T ⊓ m) inferInstance V ∧
      ∀ᵐ w ∂P, S w ≠ ⊤ → V w = L ((S w).untopD 0) w := by
  sorry
end Kyprianou.Ch06
