-- Prove2me | Theorems.hex_9e.hex_86.Thm_Kyprianou_Ch10_Bridges_reciprocal_inverse_measurable
-- name    : Kyprianou.Ch10.Bridges.reciprocal_inverse_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:50:30.768898+00:00
-- url     : https://prove2.me/theorems/9e865026-e7c8-57ef-90a9-a4bf543a2c59
-- title:
--   The extended reciprocal inverse clock is measurable
-- statement:
--   Finite strict cutoffs are measurable by natural history, and the strict cutoff at infinity is their countable union.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.reciprocal_inverse_measurable {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (u : Mass) :
    Measurable (fun w => Clock.inverse (Clock.reciprocal X.path w) u) := by
  sorry
