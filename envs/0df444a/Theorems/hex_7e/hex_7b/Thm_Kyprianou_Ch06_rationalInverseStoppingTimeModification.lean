-- Prove2me | Theorems.hex_7e.hex_7b.Thm_Kyprianou_Ch06_rationalInverseStoppingTimeModification
-- name    : Kyprianou.Ch06.rationalInverseStoppingTimeModification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:52:26.959325+00:00
-- url     : https://prove2.me/theorems/7e7b06d7-1725-5a4b-a63c-ccf55a3f001a
-- title:
--   Strict inverse clock has a rational stopping-time modification
-- statement:
--   For a right-continuous filtration and an adapted almost surely right-continuous clock, the strict inverse at each level has a stopping-time modification without requiring completeness.
-- source:
--   Kyprianou (2006), Exercises 6.5 and 6.7; rational time approximation.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem rationalInverseStoppingTimeModification {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hF : IsFiltration F) (hR : IsRightContinuousFiltration F)
    (hA : ∀ t, @Measurable Omega NNReal (F t) inferInstance (L t))
    (hpath : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => L u w) (Ici t) t)
    (s : NNReal) :
    ∃ T : Omega → WithTop NNReal, IsStopTime F T ∧
      T =ᵐ[P] inverseLocalTime L s := by
  sorry
end Kyprianou.Ch06
