-- Prove2me | Theorems.hex_90.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_locally_integrable_positive_time_primitive_continuous
-- name    : Kyprianou.Ch10.LampertiRepair.locally_integrable_positive_time_primitive_continuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:19:10.273172+00:00
-- url     : https://prove2.me/theorems/908e80d5-8ca9-5f7c-b4c0-f31142f909a7
-- title:
--   A locally integrable positive-time primitive is continuous
-- statement:
--   Every time has an integer upper bound; continuity on that bounded window gives continuity on the nonnegative axis.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.locally_integrable_positive_time_primitive_continuous (f : ℝ → ℝ)
    (h : ∀ n : ℕ, IntegrableOn f (Ioc (0 : ℝ) (n : ℝ))) :
    Continuous (fun t : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (t : ℝ), f r) := by sorry
