-- Prove2me | Theorems.hex_b6.hex_ec.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_lamperti_has_cadlag_population
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_has_cadlag_population
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:53:09.429575+00:00
-- url     : https://prove2.me/theorems/b6ece3b6-8eb3-5408-9985-4e642cf45885
-- title:
--   The actual forward Lamperti population has càdlàg paths
-- statement:
--   Use finite left-clock limits, countably simultaneous escape tests, and the zero initial state absorbed almost surely.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_lamperti_has_cadlag_population {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hExp : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law x) kill T.killing)
    (Y : CSBPRaw Ω) (hLaw : ∀ x : Time, Y.law x = X.law (x : ℝ))
    (hRead : ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ),
      ∀ t : Time, Y.process t w = lampertiForward X kill w t)
    (hZero : ∀ᵐ w ∂Y.law 0, ∀ t : Time, Y.process t w = 0) :
    HasCadlagPaths Y := by
  sorry
