-- Prove2me | Theorems.hex_7d.hex_e0.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_volterra_characteristic
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_volterra_characteristic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T18:21:19.438663+00:00
-- url     : https://prove2.me/theorems/7de09558-afb4-510f-8a42-01bd4fd8b99d
-- title:
--   The actual forward Lamperti population has the characteristic Laplace transform
-- statement:
--   Apply characteristic uniqueness to the actual compensated Volterra equation on the original population law.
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

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_volterra_characteristic {Ω : Type} [m : MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hK : HasKilledLaplaceExponent X kill T)
    (hJoint : Measurable (fun z : Time × Ω => lampertiForward X kill z.2 z.1))
    (hRight : ∀ w t, ContinuousWithinAt (lampertiForward X kill w) (Ici t) t)
    (x : Time) (hx : 0 < x)
    (hExp : Killing.HasExponentialKilling (X.law x) kill T.killing)
    (q a H : ℝ) (hq : 0 < q) (ha : 0 ≤ a) (haH : a < H)
    (y : ℝ → ℝ) (hy0 : y 0 = q)
    (hy : ∀ t ∈ Icc 0 H, 0 < y t ∧
      HasDerivWithinAt y (-(Mechanism.psi T (Real.toNNReal (y t)))) (Icc 0 H) t) :
    (∫ w, (expNegMass (Real.toNNReal q) (lampertiForward X kill w (Real.toNNReal a))).toReal ∂X.law x) =
      Real.exp (-(y a*(x : ℝ))) := by
  sorry
