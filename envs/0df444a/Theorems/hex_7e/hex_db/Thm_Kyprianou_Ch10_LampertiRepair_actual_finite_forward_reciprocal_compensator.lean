-- Prove2me | Theorems.hex_7e.hex_db.Thm_Kyprianou_Ch10_LampertiRepair_actual_finite_forward_reciprocal_compensator
-- name    : Kyprianou.Ch10.LampertiRepair.actual_finite_forward_reciprocal_compensator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:47:54.828211+00:00
-- url     : https://prove2.me/theorems/7edbe6ba-baee-5e6f-850c-b8f31957b6e8
-- title:
--   Finite original forward reciprocal compensator
-- statement:
--   At the finite physical cap, the actual reciprocal time change gives the population exponential drift over the operational time interval.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.actual_finite_forward_reciprocal_compensator {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : Measurable (fun t : Time => X.path t w))
    (hY : Measurable (fun t : Time => lampertiForward X kill w t))
    (b u q : Time) (hq : 0 < (q : ℝ))
    (hCap : (b : Mass) = min (Clock.inverse (Clock.reciprocal X.path w) (u : Mass)) (kill w))
    (hB : Clock.reciprocal X.path w b ≤ (u : Mass))
    (hPath : ContinuousWithinAt (fun t : Time => X.path t w) (Ici b) b)
    (hτ : (b : Mass) ≤ Levy.firstStrictNegative X.path w) :
    let L (r : ℝ) := if (Real.toNNReal r : Mass) < kill w
      then Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w)) else 0
    let G (z : Mass) := z.toReal * (expNegMass q z).toReal
    (∫ r in Ioc (0 : ℝ) (b : ℝ), L r) =
      ∫ s in Ioc (0 : ℝ) (u : ℝ), G (lampertiForward X kill w (Real.toNNReal s)) := by
  sorry
