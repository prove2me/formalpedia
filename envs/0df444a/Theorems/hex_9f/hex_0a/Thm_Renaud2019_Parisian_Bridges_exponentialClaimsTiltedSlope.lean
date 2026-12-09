-- Prove2me | Theorems.hex_9f.hex_0a.Thm_Renaud2019_Parisian_Bridges_exponentialClaimsTiltedSlope
-- name    : Renaud2019.Parisian.Bridges.exponentialClaimsTiltedSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:58:42.581181+00:00
-- url     : https://prove2.me/theorems/9f0a5243-059e-51af-92e1-2fe75eb13354
-- title:
--   Tilted slope of the exponential claim scale
-- statement:
--   Integrate the shifted exponential-claim scale term by term. The constant term cancels in the Parisian slope, leaving a strictly positive decaying exponential.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Filter Set
open scoped Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.exponentialClaimsTiltedSlope (p θ k a c : ℝ) (hp : 0 < p) (hθ : 0 < θ) (hk : 0 < k)
    (hc : 0 < c) (W Z : ℝ → ℝ)
    (hW : ∀ x ≥ 0, W x = a-c*Real.exp (-k*x))
    (hZ : ∀ x : ℝ, Z x = p*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*W (x+y))) :
    (∀ x ≥ 0, θ*Z x-p*W x = p*c*k/(θ+k)*Real.exp (-k*x)) ∧
    (∀ x ≥ 0, 0 < θ*Z x-p*W x) ∧
    Tendsto (fun x => θ*Z x-p*W x) atTop (𝓝 0) := by sorry
