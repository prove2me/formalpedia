-- Prove2me | Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch10_LampertiRepair_reverse_clock_compensator_uses_extended_laplace_kernel
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_clock_compensator_uses_extended_laplace_kernel
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T07:25:33.568488+00:00
-- url     : https://prove2.me/theorems/d65555d6-a281-5042-80ae-057794bc564a
-- title:
--   Stopped reverse-clock compensation is the branching exponent times the extended Laplace test integral
-- statement:
--   Every strict operational interior sample has positive finite mass. The real exponential equals the extended population kernel there, and Lebesgue measure ignores any different value at the single endpoint.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reverse_clock_compensator_uses_extended_laplace_kernel
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (clip : ℝ → ℝ≥0) (b : Time) (hclip : Measurable clip)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (clip r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (clip r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal w = clip r)
    (q a : Time) (k : ℝ) :
    let E (s : ℝ) := Y (min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal s)) (b : Mass)).toNNReal w
    let L := (min (a : Mass) (Clock.occupation Y w b)).toReal
    (∫ s in Ioc 0 L, k * Real.exp (-((q : ℝ) * (E s).toReal))) =
      k * ∫ s in Ioc 0 L, (expNegMass q (E s)).toReal := by sorry
