-- Prove2me | Theorems.hex_ce.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_actual_infinite_forward_reciprocal_compensator
-- name    : Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_reciprocal_compensator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:25:10.480193+00:00
-- url     : https://prove2.me/theorems/ce8e9eaa-9a67-54e3-88db-cdf4b70fb378
-- title:
--   Reciprocal transport up to an infinite physical cap
-- statement:
--   Exhaust the real physical time and transport the occupation integral up to the exact finite operational budget.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_reciprocal_compensator {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : Measurable (fun t : Time => X.path t w))
    (hY : Measurable (fun t : Time => lampertiForward X kill w t))
    (u q : Time) (hq : 0 < (q : ℝ))
    (hKill : kill w = ⊤) (hτ : Levy.firstStrictNegative X.path w = ⊤)
    (hB : ∀ t : Time, Clock.reciprocal X.path w t ≤ (u : Mass)) :
    let F (z : Mass) := z.toReal * (expNegMass q z).toReal
    Tendsto (fun t : Time => ∫ r in Ioc (0 : ℝ) (t : ℝ),
      Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w))) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) (u : ℝ), F (lampertiForward X kill w (Real.toNNReal s)))) := by
  sorry
