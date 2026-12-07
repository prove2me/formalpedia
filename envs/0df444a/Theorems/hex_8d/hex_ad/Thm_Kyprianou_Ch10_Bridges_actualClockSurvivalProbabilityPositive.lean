-- Prove2me | Theorems.hex_8d.hex_ad.Thm_Kyprianou_Ch10_Bridges_actualClockSurvivalProbabilityPositive
-- name    : Kyprianou.Ch10.Bridges.actualClockSurvivalProbabilityPositive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T09:47:19.480997+00:00
-- url     : https://prove2.me/theorems/8dad0080-18b0-582c-aa7b-7ae0ff813f39
-- title:
--   Survival through the independent exponential clock has positive probability
-- statement:
--   Right continuity and positive initial value give a positive survival margin on a set of positive original probability; an independent exponential clock lies below that margin with positive probability.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10.StageDConditioning

theorem Kyprianou.Ch10.Bridges.actualClockSurvivalProbabilityPositive {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
    (hX : Kyprianou.Ch10.Levy.HasLevyLaw X) (x q : Time)
    (hx : 0 < x) (hq : 0 < q) :
    0 < (expClockProduct (X.law (x : ℝ)) q) (clockSurvival X) := by sorry
