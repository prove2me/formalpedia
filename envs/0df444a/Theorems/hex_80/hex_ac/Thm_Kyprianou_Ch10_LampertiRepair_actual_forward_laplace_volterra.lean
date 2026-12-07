-- Prove2me | Theorems.hex_80.hex_ac.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_laplace_volterra
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_laplace_volterra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:54:01.09877+00:00
-- url     : https://prove2.me/theorems/80ac7246-5b00-51e1-bdcc-206193aab34e
-- title:
--   The actual forward Laplace mean solves the original Volterra equation
-- statement:
--   The exact stopped compensated mean and jointly measurable true paths permit integration of the branching generator.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_laplace_volterra {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hSect : ∀ t, Measurable (fun w => lampertiForward X kill w t))
    (hRight : ∀ w t, ContinuousWithinAt (lampertiForward X kill w) (Ici t) t)
    (x u q : Time) (hx : 0 < (x : ℝ)) (hq : 0 < (q : ℝ))
    (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing) :
    let Y (t : Time) (w : Ω) := lampertiForward X kill w t
    let P := X.law x
    (∫ w, (expNegMass q (Y u w)).toReal ∂P) =
      Real.exp (-((q : ℝ)*(x : ℝ))) + Mechanism.psi T q *
        (∫ s in Ioc (0 : ℝ) (u : ℝ), ∫ w, (Y (Real.toNNReal s) w).toReal *
          (expNegMass q (Y (Real.toNNReal s) w)).toReal ∂P) := by
  sorry
