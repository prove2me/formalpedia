-- Prove2me | Theorems.hex_d7.hex_76.Thm_Kyprianou_Ch09_McKean_mckeanScalePayoffSplit
-- name    : Kyprianou.Ch09.McKean.mckeanScalePayoffSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T03:59:01.853603+00:00
-- url     : https://prove2.me/theorems/d7767737-74c7-5464-8a34-0e789af43a70
-- title:
--   Split the stopped put reward into two exit transforms
-- statement:
--   At lower contact expand the positive-part put reward into the discounted constant and exponential terms.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.Tactic.Ring

open MeasureTheory Filter Kyprianou.Ch09.B1
open scoped NNReal
set_option autoImplicit false

/-- At a finite lower contact the put payoff is affine in the stock price,
so it is a signed combination of the two bounded tilted passage payoffs. -/

theorem Kyprianou.Ch09.McKean.mckeanScalePayoffSplit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (q K x z : ℝ) (hq : 0 ≤ q) (hz : Real.exp z ≤ K)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (hState : Measurable (fun w => X ((τ w).untopD 0) w))
    (hContact : ∀ᵐ w ∂P, ∀ t : ℝ≥0, τ w = (t : WithTop ℝ≥0) → x + X t w ≤ z) :
    let a := fun w => match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ))
    let b := fun w => match τ w with
      | ⊤ => (0 : ℝ)
      | (t : ℝ≥0) => Real.exp (-q * (t : ℝ) + (X t w + (x-z)))
    (∫ w, stoppedGain X (putGain K) q x (fun _ => 0) τ w ∂P) =
      K * (∫ w, a w ∂P) - Real.exp z * (∫ w, b w ∂P) := by sorry
