-- Prove2me | Theorems.hex_aa.hex_22.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_inverse_pushes_lebesgue_to_weighted_time
-- name    : Kyprianou.Ch10.LampertiRepair.finite_occupation_inverse_pushes_lebesgue_to_weighted_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:55:17.865169+00:00
-- url     : https://prove2.me/theorems/aa22d266-1532-50dd-87d4-a92432be96a9
-- title:
--   The finite occupation inverse sends Lebesgue measure to weighted physical time
-- statement:
--   Identify finite measures on half-lines, allowing zero or infinite weights.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_occupation_inverse_pushes_lebesgue_to_weighted_time
    (Y : Time → Unit → Mass) (b : Time) (hb : Clock.occupation Y () b ≠ ⊤) :
    let A := Clock.occupation Y ()
    let g (s : ℝ) :=
      (min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)).toReal
    ((volume : Measure ℝ).restrict (Ioc 0 (A b).toReal)).map g =
      ((volume : Measure ℝ).withDensity (fun r => Y (Real.toNNReal r) ())).restrict
        (Ioc 0 (b : ℝ)) := by sorry
