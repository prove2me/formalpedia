-- Prove2me | Theorems.hex_87.hex_c1.Thm_Kyprianou_Ch10_LampertiRepair_real_splice_time_conversion
-- name    : Kyprianou.Ch10.LampertiRepair.real_splice_time_conversion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:30:52.702284+00:00
-- url     : https://prove2.me/theorems/87c172f4-8a38-5208-b42d-75e149a9d011
-- title:
--   The elapsed real time agrees with the nonnegative splice clock
-- statement:
--   Coercions preserve the strict cut and elapsed time on the nonnegative original time domain.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.real_splice_time_conversion (l : ℝ≥0∞) (hl : l ≠ ⊤) (t : ℝ) (ht : 0 ≤ t) :
    (l < (Real.toNNReal t : ℝ≥0∞) ↔ l.toReal < t) ∧
    Real.toNNReal t - l.toNNReal = Real.toNNReal (t - l.toReal) := by sorry
