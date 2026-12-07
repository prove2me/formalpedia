-- Prove2me | Theorems.hex_57.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_reflected_shift_remains_right_continuous
-- name    : Kyprianou.Ch10.LampertiRepair.reflected_shift_remains_right_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:21:40.196518+00:00
-- url     : https://prove2.me/theorems/57c77d6a-5dbc-5f8f-8ca7-eb15c9702be4
-- title:
--   Shifted reflected paths remain right continuous
-- statement:
--   Compose right-continuous evaluations with a deterministic time translation and affine reflection.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter
open scoped NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.reflected_shift_remains_right_continuous (f : Time → ℝ)
    (hR : ∀ s, ContinuousWithinAt f (Ici s) s) (a r : Time) :
    ContinuousWithinAt (fun t => f a - f (a+t)) (Ici r) r := by
  sorry
