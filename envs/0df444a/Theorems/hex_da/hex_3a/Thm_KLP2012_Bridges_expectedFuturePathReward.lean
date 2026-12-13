-- Prove2me | Theorems.hex_da.hex_3a.Thm_KLP2012_Bridges_expectedFuturePathReward
-- name    : KLP2012.Bridges.expectedFuturePathReward
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:51:03.349833+00:00
-- url     : https://prove2.me/theorems/da3a9dc2-3426-5209-963b-a3ef598a57fd
-- title:
--   Expectation of future-path reward after a deterministic horizon
-- statement:
--   Apply the exact independent future path product law to measurable history and integrate by Fubini.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.expectedFuturePathReward {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s : ℝ≥0) (H : Ω → E) (hH : Measurable[𝓕 s] H)
    (A : Set Ω) (hA : MeasurableSet[𝓕 s] A)
    (F : E × (ℝ≥0 → ℝ) → ℝ) (hF : Measurable F) (M : ℝ) (hM0 : 0≤M) (hB : ∀ p,‖F p‖≤M) :
    (∫ ω in A,F (H ω,fun u=>X.X (s+u) ω-X.X s ω) ∂P) =
      ∫ ω in A,∫ ξ,F (H ω,fun u=>X.X u ξ) ∂P ∂P  := by sorry
