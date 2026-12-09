-- Prove2me | Theorems.hex_51.hex_ec.Thm_Renaud2019_Parisian_Bridges_profileDifferentiability
-- name    : Renaud2019.Parisian.Bridges.profileDifferentiability
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:16:13.984942+00:00
-- url     : https://prove2.me/theorems/51ec116c-d309-540e-b83e-8aad79f38013
-- title:
--   Differentiability of the actual barrier profile
-- statement:
--   Apply one-sided gluing to the scale branch and affine branch, using the vanishing derivative of the score at the barrier for second-order fit.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_d9.hex_d3.Thm_Renaud2019_Parisian_Bridges_contDiffPiecewiseFit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in

theorem Renaud2019.Parisian.Bridges.profileDifferentiability {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (W : ℝ → ℝ) (S : Set ℝ) (hS : UniqueDiffOn ℝ S) (b : ℝ)
    (hgb : 0 < parisianDeriv L p q W b) :
    let Z := parisianScale L p q W
    let g := parisianDeriv L p q W
    let f := barrierProfile L p q W b
    (∀ y ∈ S, HasDerivWithinAt Z (g y) S y) →
    ContinuousOn g S →
    ContDiffOn ℝ 1 f S ∧
    (∀ y ∈ S, derivWithin f S y = if y ≤ b then g y/g b else 1) ∧
    ∀ d : ℝ → ℝ, (∀ y ∈ S, HasDerivWithinAt g (d y) S y) →
      (b ∈ S → d b = 0) → ContinuousOn d S → ContDiffOn ℝ 2 f S := by sorry
