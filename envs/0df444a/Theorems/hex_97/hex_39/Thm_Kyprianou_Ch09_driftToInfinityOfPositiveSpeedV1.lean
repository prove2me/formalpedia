-- Prove2me | Theorems.hex_97.hex_39.Thm_Kyprianou_Ch09_driftToInfinityOfPositiveSpeedV1
-- name    : Kyprianou.Ch09.driftToInfinityOfPositiveSpeedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:00.601237+00:00
-- url     : https://prove2.me/theorems/97397674-d5b1-5bae-bd2a-97b5f9b7e289
-- title:
--   Positive asymptotic speed implies divergence to infinity
-- statement:
--   A real path whose ratio to physical time tends to a positive constant diverges to positive infinity.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.OrderClosedExtr

open Filter
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch09.driftToInfinityOfPositiveSpeedV1 (x : ℝ≥0 → ℝ) (m : ℝ) (hm : 0 < m)
    (h : Tendsto (fun t : ℝ≥0 => x t / (t : ℝ)) atTop (nhds m)) :
    Tendsto x atTop atTop := by sorry
