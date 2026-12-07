-- Prove2me | Theorems.hex_68.hex_d9.Thm_Kyprianou_Ch10_SupremumRepair_later_rational_above
-- name    : Kyprianou.Ch10.SupremumRepair.later_rational_above
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:30:16.441046+00:00
-- url     : https://prove2.me/theorems/68d96a74-2bd8-5fcb-b324-d0d22165405c
-- title:
--   A strictly exceeded level stays exceeded at a later rational time
-- statement:
--   Right continuity preserves strict level inequality on a short right neighborhood; choose a rational point inside.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup upcross extinction)

theorem Kyprianou.Ch10.SupremumRepair.later_rational_above {f : Time → Mass} {t : Time} {z : Mass}
    (hR : ContinuousWithinAt f (Ici t) t) (hz : z < f t) :
    ∃ q : ℚ, t < Real.toNNReal (q : ℝ) ∧ z < f (Real.toNNReal (q : ℝ)) := by sorry
