-- Prove2me | Theorems.hex_75.hex_9d.Thm_Kyprianou_Ch10_Exercise102Repair_conditioned_low_return_density
-- name    : Kyprianou.Ch10.Exercise102Repair.conditioned_low_return_density
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:37:44.783475+00:00
-- url     : https://prove2.me/theorems/759d4b07-7395-5360-aa80-2a7667467a6b
-- title:
--   Finite-history densities bound a return from high to low values
-- statement:
--   Apply the first-observation bound twice, once in each direction. The chance of returning below the low density after reaching the high density is at most their ratio.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

theorem Kyprianou.Ch10.Exercise102Repair.conditioned_low_return_density
    {Ω ι : Type*} [m : MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (P Q : Measure Ω) (past : ι → MeasurableSpace Ω) (hp : Monotone past)
    (hm : ∀ i, past i ≤ m) (D : ι → Ω → ℝ≥0∞)
    (hD : ∀ i, Measurable[past i] (D i))
    (hr : ∀ i (B : Set Ω), MeasurableSet[past i] B →
      Q B = ∫⁻ w in B, D i w ∂P)
    (hQ : Q univ ≤ 1) (lo hi : ℝ≥0∞) (h0 : hi ≠ 0) (ht : hi ≠ ⊤) :
    Q {w | ∃ i j : ι, i ≤ j ∧ hi ≤ D i w ∧ D j w ≤ lo} ≤ lo * hi⁻¹ := by sorry
