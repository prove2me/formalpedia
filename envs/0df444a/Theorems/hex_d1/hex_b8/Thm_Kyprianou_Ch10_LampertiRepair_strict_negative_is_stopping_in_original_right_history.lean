-- Prove2me | Theorems.hex_d1.hex_b8.Thm_Kyprianou_Ch10_LampertiRepair_strict_negative_is_stopping_in_original_right_history
-- name    : Kyprianou.Ch10.LampertiRepair.strict_negative_is_stopping_in_original_right_history
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T12:27:01.354812+00:00
-- url     : https://prove2.me/theorems/d1b824de-01dc-55a3-a909-4b684a92e1ef
-- title:
--   The first strict negative passage is a stopping time in right-continuous history
-- statement:
--   Right continuity detects every strict negative entry at rational times before the observation horizon.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.LampertiRepair.strict_negative_is_stopping_in_original_right_history {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (F : Filtration Time m)
    (hF : ∀ s t : Time, s ≤ t → Measurable[F t] (X.path s)) :
    IsStoppingTime F.rightCont (Levy.firstStrictNegative X.path) := by sorry
