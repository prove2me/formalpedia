-- Prove2me | Theorems.hex_80.hex_bf.Thm_Kyprianou_Ch10_SupremumRepair_population_sup_le_iff_rational_barrier
-- name    : Kyprianou.Ch10.SupremumRepair.population_sup_le_iff_rational_barrier
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:49:44.329937+00:00
-- url     : https://prove2.me/theorems/80bf37ce-b5c9-5fcc-9c11-6efc2dd0ac40
-- title:
--   Population supremum bounds are tested at rational times
-- statement:
--   A violation at any time gives a strictly higher rational observation by right continuity.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup upcross extinction)

theorem Kyprianou.Ch10.SupremumRepair.population_sup_le_iff_rational_barrier {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (w : Ω) (z : Mass)
    (hR : ∀ t : Time, ContinuousWithinAt (fun s => Y.process s w) (Ici t) t) :
    populationSup Y w ≤ z ↔ ∀ q : ℚ, Y.process (Real.toNNReal (q : ℝ)) w ≤ z := by
  sorry
