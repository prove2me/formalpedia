-- Prove2me | Theorems.hex_6e.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_affine_reflected_whole_levy_future
-- name    : Kyprianou.Ch10.LampertiRepair.affine_reflected_whole_levy_future
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:49:45.907484+00:00
-- url     : https://prove2.me/theorems/6ef8c3d0-93ee-591a-ac8f-1ef9455e98a8
-- title:
--   Reflection and initial capital preserve the whole future increment law
-- statement:
--   Use measurable affine maps of the full observed prefixes and of every reflected future increment.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.affine_reflected_whole_levy_future {D : Type*} [MeasurableSpace D] (P : Measure D)
    (X : ℝ≥0 → D → ℝ) (hX : ∀ t, Measurable (X t))
    (a : ℝ≥0) (x : ℝ)
    (hI : IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : P.map (fun w t => X (a+t) w - X a w) = P.map (fun w t => X t w)) :
    IndepFun (fun w t => x - X (min t a) w)
      (fun w t => (x - X (a+t) w) - (x - X a w)) P ∧
    P.map (fun w t => (x - X (a+t) w) - (x - X a w)) = P.map (fun w t => - X t w) := by
  sorry
