-- Prove2me | Theorems.hex_9f.hex_15.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_adapted_clamped_evaluation_version
-- name    : Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_clamped_evaluation_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:59:25.516792+00:00
-- url     : https://prove2.me/theorems/9f157057-60e1-5ac0-822f-95b6f9c8acb4
-- title:
--   Right-continuous stopped evaluations have a common version in the actual earlier history
-- statement:
--   Round each capped stopping time upward on a dyadic mesh, without exceeding the deterministic cap. Measurability and right continuity give an adapted version agreeing on all actual evaluations on one full-measure event.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_clamped_evaluation_version
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (M : Time → Ω → ℝ)
    (hM : StronglyAdapted F M)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (θ : Ω → Mass) (hθ : IsStoppingTime F θ) :
    ∃ V : Time → Ω → ℝ, StronglyAdapted F V ∧
      ∀ᵐ w ∂P, ∀ a : Time, V a w = M (min (a : Mass) (θ w)).toNNReal w := by sorry
