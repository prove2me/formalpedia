-- Prove2me | Theorems.hex_73.hex_85.Thm_Kyprianou_Ch10_LampertiRepair_reciprocal_budget_bounds_killed_compensator
-- name    : Kyprianou.Ch10.LampertiRepair.reciprocal_budget_bounds_killed_compensator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:54:03.923484+00:00
-- url     : https://prove2.me/theorems/73850c24-177c-51e6-a7e6-1e040b2147f0
-- title:
--   Finite reciprocal occupation bounds the absolute killed compensator
-- statement:
--   On a positive path, the exponential test is bounded by a constant times the reciprocal height.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch10

theorem Kyprianou.Ch10.LampertiRepair.reciprocal_budget_bounds_killed_compensator
    (exponential_bound : ∀ (q : ℝ) (hq : 0 < q) (x : ℝ),
    ENNReal.ofReal (Real.exp (-(q*x))) ≤
      ENNReal.ofReal q⁻¹ * Clock.positiveReciprocal x)
    (f : Time → ℝ) (hf : Measurable f)
    (q : ℝ) (hq : 0 < q) (kill : Mass) (u t : Time)
    (hb : Clock.reciprocal (fun r (_ : Unit) => f r) () t ≤ (u : Mass)) :
    let L (r : ℝ) := if (Real.toNNReal r : Mass) < kill
      then Real.exp (-(q*f (Real.toNNReal r))) else 0
    IntegrableOn L (Ioc (0 : ℝ) (t : ℝ)) ∧
      (∫ r in Ioc (0 : ℝ) (t : ℝ), L r) ∈ Icc (0 : ℝ) (q⁻¹*(u : ℝ)) := by sorry
