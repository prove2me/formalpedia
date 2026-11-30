-- Prove2me | Theorems.hex_b7.hex_d9.Thm_Kyprianou_Ch05_finiteStoppedTimeStateFutureProductV1
-- name    : Kyprianou.Ch05.finiteStoppedTimeStateFutureProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:40:25.162675+00:00
-- url     : https://prove2.me/theorems/b7d92cf6-9d3a-5583-bb68-3613d44b9c68
-- title:
--   finiteStoppedTimeStateFutureProductV1
-- statement:
--   At an almost-surely finite stopping time of a Levy process on the complete space, the stopping time and stopped state together are independent of the future increment path, which has the original path law.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.finiteStoppedTimeStateFutureProductV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → ℝ) (hX : IsLevyProcess X P)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (tau : Omega → WithTop NNReal) (hTau : IsStoppingTime F tau)
    (hfin : ∀ᵐ w ∂P, tau w ≠ ⊤)
    (r : Omega → NNReal) (hr : ∀ w, tau w ≠ ⊤ → tau w = (r w : WithTop NNReal))
    (hR : Measurable r) :
    let I := fun w => (r w,X (r w) w)
    let V := fun w u => X (r w+u) w-X (r w) w
    AEMeasurable I P ∧ AEMeasurable V P ∧
      Measure.map (fun w => (I w,V w)) P =
        (P.map I).prod (P.map (fun w u => X u w)) := by sorry
