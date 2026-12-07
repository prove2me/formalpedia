-- Prove2me | Theorems.hex_5c.hex_f0.Thm_Kyprianou_Ch10_Bridges_levy_global_joint_measurability
-- name    : Kyprianou.Ch10.Bridges.levy_global_joint_measurability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:19:53.220499+00:00
-- url     : https://prove2.me/theorems/5cf0c65f-e4f7-57d2-96ec-1bff978a6d11
-- title:
--   The actual Lévy path is jointly measurable in time and sample
-- statement:
--   Its clipped path evaluations are jointly measurable, and each evaluation eventually equals the unclipped value.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Function
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)
set_option autoImplicit false

theorem Kyprianou.Ch10.Bridges.levy_global_joint_measurability {Ω : Type*} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) : Measurable (fun p : Time × Ω => X.path p.1 p.2) := by
  sorry
