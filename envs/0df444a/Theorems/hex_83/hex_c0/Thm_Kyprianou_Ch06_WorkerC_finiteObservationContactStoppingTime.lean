-- Prove2me | Theorems.hex_83.hex_c0.Thm_Kyprianou_Ch06_WorkerC_finiteObservationContactStoppingTime
-- name    : Kyprianou.Ch06.WorkerC.finiteObservationContactStoppingTime
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:17:05.603478+00:00
-- url     : https://prove2.me/theorems/83c0260a-d8b4-5c46-b986-c8d6952efcc4
-- title:
--   Finite-grid eligible observation and its stopped information
-- statement:
--   The first eligible observation among a finite deterministic grid of adapted events is a stopping time in any filtration, is attained if finite, and precedes every eligible observation. A further adapted test at the selected observation defines an event in its stopped information.
-- source:
--   Local-time regeneration without usual filtration conditions

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.Data.Finset.Lattice.Fold
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- The first eligible observation in a finite deterministic grid is a
genuine stopping time in the raw filtration. A further adapted test at
the selected observation gives an event in its stopped information. -/

theorem Kyprianou.Ch06.WorkerC.finiteObservationContactStoppingTime {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (G : Finset NNReal) (E A : NNReal → Set Omega)
    (hE : ∀ t, @MeasurableSet Omega (F t) (E t))
    (hA : ∀ t, @MeasurableSet Omega (F t) (A t)) :
    let R : Omega → WithTop NNReal := fun w =>
      G.inf (fun t => @ite (WithTop NNReal) (w ∈ E t) (Classical.propDecidable _) (t : WithTop NNReal) ⊤)
    IsStopTime F R ∧
      (∀ w, R w ≠ ⊤ → ∃ t ∈ G, R w = (t : WithTop NNReal) ∧ w ∈ E t) ∧
      (∀ w t, t ∈ G → w ∈ E t → R w ≤ (t : WithTop NNReal)) ∧
      @MeasurableSet Omega (InformationAtStop F R)
        {w | ∃ t ∈ G, R w = (t : WithTop NNReal) ∧ w ∈ A t} := by
  sorry
