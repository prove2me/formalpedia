-- Prove2me | Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
-- name    : Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:27:57.717622+00:00
-- url     : https://prove2.me/theorems/beb24de1-afe5-52e3-81af-ed0a73262e5b
-- title:
--   Stopped information event characterisation
-- statement:
--   The generated stopped information sigma algebra consists exactly of events whose restrictions to each finite stop sublevel are observable at that time.
-- source:
--   Kyprianou (2006), Chapter 6 stopping-time regeneration; standard stopped sigma-algebra calculus.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.stoppedInformationCharacterisation {Ω : Type} (F : NNReal → MeasurableSpace Ω)
    (T : Ω → WithTop NNReal) (hT : IsStopTime F T) (A : Set Ω) :
    @MeasurableSet Ω (InformationAtStop F T) A ↔
      ∀ t : NNReal, @MeasurableSet Ω (F t) (A ∩ {w | T w ≤ (t : WithTop NNReal)}) := by
  sorry
