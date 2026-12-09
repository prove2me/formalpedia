-- Prove2me | Theorems.hex_72.hex_a1.Thm_Renaud2019_Parisian_Bridges_strictWeightedScore
-- name    : Renaud2019.Parisian.Bridges.strictWeightedScore
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:47:54.653198+00:00
-- url     : https://prove2.me/theorems/72a14998-e2db-52a3-bafb-223500b3f359
-- title:
--   Strict tilted score from a nonconstant increasing tail
-- statement:
--   The integral of the weighted scale increment is strictly positive because it is positive on the whole half-line beyond any point of strict increase.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set

noncomputable section
set_option autoImplicit false

/-- The exponentially averaged slope is strictly positive wherever the
underlying increasing function is not already constant on the right. -/

theorem Renaud2019.Parisian.Bridges.strictWeightedScore (W Z : ℝ → ℝ) (p θ x : ℝ)
    (hp : 0 < p) (hθ : 0 < θ) (hx : 0 ≤ x)
    (hmon : MonotoneOn W (Ici 0))
    (hL : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W (x+y)) (Ioi 0))
    (hZ : Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y)))
    (hstrict : ∃ t, x < t ∧ W x < W t) :
    0 < θ*Z x-p*W x := by sorry
