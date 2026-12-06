-- Prove2me | Theorems.hex_a0.hex_a2.Thm_Kyprianou_Ch09_AppellLane_oldNovikovShiryaevWithoutClockMeasurabilityFalse
-- name    : Kyprianou.Ch09.AppellLane.oldNovikovShiryaevWithoutClockMeasurabilityFalse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:03:54.07531+00:00
-- url     : https://prove2.me/theorems/a0a2bd2c-21fb-554d-81ff-add32c4e8e31
-- title:
--   Counterexample to the old Novikov–Shiryaev statement without clock measurability
-- statement:
--   The old formal Theorem 9.6 statement is false because it does not require an almost surely measurable exponential clock. For deterministic unit drift, the maximum up to a finite horizon is exactly the clock. The supplied clock can have the stated outer survival probabilities but give a nonmeasurable observed maximum. The degree-one Appell family would force this maximum to be almost surely measurable, a contradiction.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.6, old-formalization diagnosis.

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_3d.hex_57.Def_Kyprianou_Ch09_ClockCountermodel

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators

theorem Kyprianou.Ch09.AppellLane.oldNovikovShiryaevWithoutClockMeasurabilityFalse : ¬ Kyprianou.Ch09.novikovShiryaevOptimalStopping := by sorry
