-- Prove2me | Theorems.hex_61.hex_48.Thm_Kyprianou_Ch10_LampertiRepair_finite_forward_reciprocal_clock_transports_exponential
-- name    : Kyprianou.Ch10.LampertiRepair.finite_forward_reciprocal_clock_transports_exponential
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:34:35.65167+00:00
-- url     : https://prove2.me/theorems/61488aa3-cec8-59df-a23d-fec8b9b36b59
-- title:
--   A finite reciprocal clock transports the original exponential test
-- statement:
--   The inverse pushes operational Lebesgue measure to reciprocal-weighted time; observed positive height cancels the reciprocal density.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.finite_forward_reciprocal_clock_transports_exponential
    (X : Time → ℝ) (hX : Measurable X) (b q : Time)
    (hb : Clock.reciprocal (fun t (_ : Unit) => X t) () b ≠ ⊤) :
    let A := Clock.reciprocal (fun t (_ : Unit) => X t) ()
    let g (s : ℝ) := (min (Clock.inverse A (ENNReal.ofReal s)) (b : Mass)).toNNReal
    (∫ r in Ioc (0 : ℝ) (b : ℝ), Real.exp (-((q : ℝ)*X (Real.toNNReal r)))) =
      ∫ s in Ioc (0 : ℝ) (A b).toReal,
        X (g s) * Real.exp (-((q : ℝ)*X (g s))) := by sorry
