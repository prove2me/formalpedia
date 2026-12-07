-- Prove2me | Theorems.hex_c0.hex_41.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_compensated_terminal_limit
-- name    : Kyprianou.Ch10.LampertiRepair.actual_forward_compensated_terminal_limit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T16:25:19.653695+00:00
-- url     : https://prove2.me/theorems/c041d10e-3f6e-5bbc-a340-f0e25f9050c7
-- title:
--   The actual forward stopped martingale has the population terminal form
-- statement:
--   Combine the finite and infinite physical cap cases, using the exact population exponential and clock integrals.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_forward_compensated_terminal_limit {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : Measurable (fun t : Time => X.path t w))
    (hY : Measurable (fun t : Time => lampertiForward X kill w t))
    (hRight : ∀ t, ContinuousWithinAt (fun s : Time => X.path s w) (Ici t) t)
    (hStart : 0 < X.path 0 w) (u q : Time) (hq : 0 < (q : ℝ)) (ψ : ℝ)
    (hInv : Clock.inverse (Clock.reciprocal X.path w) (u : Mass) ≤ Levy.firstStrictNegative X.path w)
    (hBud : ∀ t : Time, (t : Mass) ≤ Clock.inverse (Clock.reciprocal X.path w) (u : Mass) →
      Clock.reciprocal X.path w t ≤ (u : Mass))
    (hEsc : kill w = ⊤ → Clock.inverse (Clock.reciprocal X.path w) (u : Mass) = ⊤ →
      Tendsto (fun s : Time => X.path s w) atTop atTop) :
    let b := min (Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) (kill w)
    let L (t : Time) := if (t : Mass) < kill w then Real.exp (-((q : ℝ)*X.path t w)) else 0
    let F (z : Mass) := z.toReal * (expNegMass q z).toReal
    let M (t : Time) := L t - ψ * (∫ r in Ioc (0 : ℝ) (t : ℝ), L (Real.toNNReal r))
    Tendsto (fun t : Time => M (min (t : Mass) b).toNNReal) atTop
      (𝓝 ((expNegMass q (lampertiForward X kill w u)).toReal -
        ψ * ∫ s in Ioc (0 : ℝ) (u : ℝ), F (lampertiForward X kill w (Real.toNNReal s)))) := by
  sorry
