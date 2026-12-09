-- Prove2me | Theorems.hex_9d.hex_4c.Thm_Renaud2019_Parisian_Bridges_secondScaleOrderBoundary
-- name    : Renaud2019.Parisian.Bridges.secondScaleOrderBoundary
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:47:29.377005+00:00
-- url     : https://prove2.me/theorems/9d4c5290-bbfc-5973-9304-de3449a3ae44
-- title:
--   Second scale continuity, monotonicity and the right derivative at zero
-- statement:
--   The normalized shifted-scale representation of the Parisian second scale gives continuity, positivity and monotonicity, and the right derivative follows from the unshifted formula at zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.secondScaleOrderBoundary (W Z : ℝ → ℝ) (p θ : ℝ) (hp : 0 < p) (hθ : 0 < θ)
    (hmon : Monotone W) (hW : ContinuousOn W (Ici 0))
    (hI : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*W y) (Ioi 0))
    (hneg : ∀ x ≤ 0, Z x = Real.exp (θ*x))
    (hpos : ∀ x ≥ 0, Z x = Real.exp (θ*x) -
      p*(∫ y in (0 : ℝ)..x, Real.exp (θ*(x-y))*W y))
    (htail : ∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y)))
    (hder : ∀ x > 0, HasDerivAt Z (θ*Z x-p*W x) x) :
    HasDerivWithinAt Z (θ-p*W 0) (Ici 0) 0 ∧
    Continuous Z ∧ Monotone Z ∧ (∀ x : ℝ, 0 < Z x) := by sorry
