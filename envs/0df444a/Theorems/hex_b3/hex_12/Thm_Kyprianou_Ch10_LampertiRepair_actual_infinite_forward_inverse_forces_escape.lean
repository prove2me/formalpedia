-- Prove2me | Theorems.hex_b3.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_actual_infinite_forward_inverse_forces_escape
-- name    : Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_inverse_forces_escape
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:54:23.943208+00:00
-- url     : https://prove2.me/theorems/b3125353-2650-57ab-a23f-3779400cf8e1
-- title:
--   At an infinite forward inverse the original driver escapes to infinity
-- statement:
--   Bound the stopped right-continuous martingale, take its limit, and use finite reciprocal occupation to exclude a positive limiting exponential.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_inverse_forces_escape {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (x u q : Time) (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (hq : 0 < (q : ℝ)) :
    ∀ᵐ w ∂X.law x, kill w = ⊤ → Clock.inverse (Clock.reciprocal X.path w) (u : Mass) = ⊤ →
      Tendsto (fun s : Time => X.path s w) atTop atTop := by
  sorry
