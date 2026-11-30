-- Prove2me | Theorems.hex_67.hex_13.Thm_AvramDividend_Classical_avram_locmoll_uniform_capped_transition_generator
-- name    : AvramDividend.Classical.avram_locmoll_uniform_capped_transition_generator
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:49:47.664132+00:00
-- url     : https://prove2.me/theorems/6713655c-edd0-5200-8624-20f536fafab4
-- title:
--   Uniform small-time discounted generator expansion for a capped smooth test on a positive compact band
-- statement:
--   The discounted Lévy transition of the bounded capped C2 test has a first-order expansion uniform on the compact reserve band, with generator of the original smooth test. The cap is separated from the band by one; negative jumps never cross the cap. This isolates the deterministic semigroup estimate from predictable sampling.
-- source:
--   Avram Proposition 4(i), (5.8); parent 5edfd1d5-71d9-4937-a68d-dfb3a1c99599; Protter II.7.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_uniform_capped_transition_generator
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (δ R : ℝ) (hδ : 0 < δ) (hδR : δ < R)
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0) :
    let f : ℝ → ℝ := fun y => g (min y (R+1))
    ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in nhdsWithin (0 : ℝ) (Ioi 0),
      ∀ y ∈ Icc δ R,
      |Real.exp (-(q*h)) * (∫ ω, f (y + X.X h.toNNReal ω) ∂P) -
        g y - h*(X.generator g y - q*g y)| ≤ h*ε := by sorry
