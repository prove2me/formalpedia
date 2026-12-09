-- Prove2me | Theorems.hex_6c.hex_a4.Thm_Noba2021_Bridges_candidatePositiveFromLowerRegularity
-- name    : Noba2021.Bridges.candidatePositiveFromLowerRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:49:24.425516+00:00
-- url     : https://prove2.me/theorems/6ca4a68d-1dcf-5937-8f36-ca45c17f5008
-- title:
--   The optimal candidate width is positive when the origin is downward regular
-- statement:
--   The limiting discounted drawdown is one and beta is greater than one, excluding all sufficiently small widths.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_29.hex_8e.Thm_Noba2021_Bridges_drawdownDiscountAtZeroFromLowerRegularity
import Theorems.hex_5d.hex_23.Thm_Noba2021_candidate_properties
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.candidatePositiveFromLowerRegularity {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0<q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1<β)
    (hDown : ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0) :
    0 < candidate M q β := by sorry
