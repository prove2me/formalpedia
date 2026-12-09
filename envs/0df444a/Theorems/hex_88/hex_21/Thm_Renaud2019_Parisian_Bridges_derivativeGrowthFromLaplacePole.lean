-- Prove2me | Theorems.hex_88.hex_21.Thm_Renaud2019_Parisian_Bridges_derivativeGrowthFromLaplacePole
-- name    : Renaud2019.Parisian.Bridges.derivativeGrowthFromLaplacePole
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:56:04.747654+00:00
-- url     : https://prove2.me/theorems/882115f6-c42a-5250-a539-5e0ff0d2f9b7
-- title:
--   Scale derivative divergence from the Laplace pole
-- statement:
--   If the derivative never rises, the scale is bounded by an affine envelope. This yields a bounded transform near a positive root, contradicting the pole. Convex secants then imply strict increase at large reserves and divergence.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.derivativeGrowthFromLaplacePole (W : ℝ → ℝ) (α : ℝ) (hα : 0 < α)
    (hN : ∀ x ≥ (0 : ℝ), 0 ≤ W x) (hM : MonotoneOn W (Ici 0))
    (hD : ∀ x > 0, DifferentiableAt ℝ W x)
    (hConv : ConvexOn ℝ (Ioi 0) (deriv W))
    (hInt : ∀ s > α, IntegrableOn (fun x : ℝ => Real.exp (-s*x)*W x) (Ioi 0))
    (hPole : ∀ C : ℝ, ∃ s > α, C < ∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x) :
    Tendsto (deriv W) atTop atTop ∧ ∃ c > (0 : ℝ), StrictMonoOn (deriv W) (Ioi c) := by sorry
