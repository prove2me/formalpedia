-- Prove2me | Theorems.hex_b6.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_original_reciprocal_inverse_is_stopping_time
-- name    : Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_is_stopping_time
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:08:20.145696+00:00
-- url     : https://prove2.me/theorems/b60428d6-84f7-526f-81f1-96c6f5c90004
-- title:
--   The original reciprocal inverse is a stopping time in the right-continuous history
-- statement:
--   Strict cutoffs are already observable in each original natural history; pass to right-continuous history for weak cutoffs.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Process.Stopping

set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.original_reciprocal_inverse_is_stopping_time {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (u : Mass)
    (F : Filtration Time m) (hF : ∀ t, levyNaturalPast X t ≤ F t)
    :
    IsStoppingTime F.rightCont (fun w => Clock.inverse (Clock.reciprocal X.path w) u) := by sorry
