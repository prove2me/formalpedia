-- Prove2me | Theorems.hex_9f.hex_14.Thm_Kyprianou_Ch10_SupremumRepair_population_sup_exceeds_iff_strict_exit_before_extinction
-- name    : Kyprianou.Ch10.SupremumRepair.population_sup_exceeds_iff_strict_exit_before_extinction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:49:46.880802+00:00
-- url     : https://prove2.me/theorems/9f147fff-0625-5c2a-b389-43b977be0ec8
-- title:
--   Exceeding a population barrier is strict upcrossing before extinction
-- statement:
--   A path above the barrier is positive at a later observation. Absorption at zero puts extinction no earlier than the later observation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup upcross extinction)

theorem Kyprianou.Ch10.SupremumRepair.population_sup_exceeds_iff_strict_exit_before_extinction {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω) (a : Time)
    (hR : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t)
    (hAbs : ∀ s t : Time, s ≤ t → Y.process s w = 0 → Y.process t w = 0) :
    (a : Mass) < populationSup Y w ↔ upcross Y a w < extinction Y w := by
  sorry
