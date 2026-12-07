-- Prove2me | Theorems.hex_5a.hex_20.Thm_Kyprianou_Ch10_Grey_expected_averaged_mesh_discount_upper
-- name    : Kyprianou.Ch10.Grey.expected_averaged_mesh_discount_upper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T17:57:29.910742+00:00
-- url     : https://prove2.me/theorems/5a201779-57c2-5547-8c75-c2a7420c8998
-- title:
--   Uniform shifted mesh discount bounds control the expected exact discount
-- statement:
--   Apply extended Jensen pathwise and use Tonelli to integrate the uniform bound over the shift.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory Set Filter Function
open scoped ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.expected_averaged_mesh_discount_upper {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℝ × Ω → Mass) (hf : Measurable f) (q h : ℝ) (hq : 0 ≤ q)
    (hh : 0 < h) (n : ℕ) (c : Mass)
    (hb : ∀ a ∈ Ioc (0 : ℝ) h,
      (∫⁻ w, Immigration.expNegExtended (ENNReal.ofReal (q*h) *
         ∑ i ∈ Finset.range n, f (a+(i : ℝ)*h,w)) ∂P) ≤ c) :
    (∫⁻ w, Immigration.expNegExtended (ENNReal.ofReal q *
      ∫⁻ s in Ioc (0 : ℝ) ((n : ℝ)*h), f (s,w) ∂volume) ∂P) ≤ c := by sorry
