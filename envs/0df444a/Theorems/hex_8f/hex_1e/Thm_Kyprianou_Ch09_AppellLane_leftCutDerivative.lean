-- Prove2me | Theorems.hex_8f.hex_1e.Thm_Kyprianou_Ch09_AppellLane_leftCutDerivative
-- name    : Kyprianou.Ch09.AppellLane.leftCutDerivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T20:20:11.937171+00:00
-- url     : https://prove2.me/theorems/8f1ec9c0-083c-5a61-9a7e-132b0eaafcf5
-- title:
--   Left derivative of a truncated expectation at a zero of its integrand
-- statement:
--   The left derivative of an expected payoff cut at a zero is the integrated derivative on the strictly above-cut region, provided the proposed local derivative envelope is integrable.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology ENNReal

/-- The left derivative of a truncated average at its cutoff depends only on
the atom at zero. All strictly positive observations drop out pointwise as
the argument approaches the cutoff. -/

theorem Kyprianou.Ch09.AppellLane.leftCutDerivative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (hY0 : ∀ᵐ w ∂P, 0 ≤ Y w)
    (f : ℝ → ℝ) (z d C : ℝ) (hf : Continuous f) (hz : f z = 0)
    (hd : HasDerivAt f d z) (hC : 0 ≤ C)
    (hLip : ∀ u ∈ Icc (z - 1) z, |f u| ≤ C * |u - z|) :
    HasDerivWithinAt (fun x => ∫ w, if x + Y w < z then f (x + Y w) else 0 ∂P)
      (d * (P {w | Y w = 0}).toReal) (Iic z) z := by sorry
