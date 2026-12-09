-- Prove2me | Theorems.hex_c4.hex_51.Thm_Noba2021_Bridges_exteriorGeneratorFromExpectedOccupation
-- name    : Noba2021.Bridges.exteriorGeneratorFromExpectedOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:22.02512+00:00
-- url     : https://prove2.me/theorems/c451335c-9b0b-51d2-90f1-abf9e2f56fd8
-- title:
--   Nonpositive expected occupation forces a concave exterior generator to be nonpositive
-- statement:
--   A positive value above the candidate forces a positive integral near that barrier, while the interior generator is zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.exteriorGeneratorFromExpectedOccupation (g : ℝ → ℝ) (a : ℝ) (ha : 0≤a) (hm : Measurable g)
    (hC : ConcaveOn ℝ (Ici a) g) (hGa : 0≤g a)
    (hZero : ∀ x∈Ico (0:ℝ) a,g x=0)
    (κ : ℝ → Measure ℝ)
    (hSupp : ∀ b>a, κ b (Icc 0 b)ᶜ=0)
    (hMass : ∀ b>a, 0<κ b (Icc ((a+b)/2) b))
    (hI : ∀ b>a, Integrable g (κ b))
    (h : ∀ b>a, (∫ y,g y ∂κ b)≤0) :
    ∀ x≥a,g x≤0 := by sorry
