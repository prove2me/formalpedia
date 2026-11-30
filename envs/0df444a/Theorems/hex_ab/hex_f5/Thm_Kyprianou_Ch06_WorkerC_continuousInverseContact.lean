-- Prove2me | Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
-- name    : Kyprianou.Ch06.WorkerC.continuousInverseContact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:25:20.564171+00:00
-- url     : https://prove2.me/theorems/abf5f99a-4939-5392-beff-6c038b238985
-- title:
--   Finite inverse at its clock level is a maximum-contact time
-- statement:
--   If the clock value equals the level at its finite inverse, the inverse is an actual contact time, by right continuity and the Stieltjes support assumption.
-- source:
--   Kyprianou (2006), Chapter 6, regular-clock ladder restart.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.continuousInverseContact {Ω : Type} (X : NNReal → Ω → Real)
    (L : NNReal → Ω → NNReal) (w : Ω)
    (hX : ∀ t, ContinuousWithinAt (fun r => X r w) (Ici t) t)
    (hb : ∀ t, BddAbove ((fun r => X r w) '' Icc 0 t))
    (hm : Monotone (fun t => L t w))
    (hsupp : HasLocalTimeSupportAtMaximum X L w)
    (s u : NNReal) (hu : inverseLocalTime L s w = (u : WithTop NNReal))
    (hLu : L u w = s) :
    X u w = runningMaximum X u w := by
  sorry
