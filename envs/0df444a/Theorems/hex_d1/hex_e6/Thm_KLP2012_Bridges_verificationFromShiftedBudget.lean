-- Prove2me | Theorems.hex_d1.hex_e6.Thm_KLP2012_Bridges_verificationFromShiftedBudget
-- name    : KLP2012.Bridges.verificationFromShiftedBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:58:36.907012+00:00
-- url     : https://prove2.me/theorems/d1e6b649-5362-5114-9d79-1f4aeded2869
-- title:
--   A shifted discounted budget implies stochastic verification
-- statement:
--   Send the positive initial-reserve shift to zero by one-sided continuity, then take the supremum over the exact admissible families.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped Topology NNReal ENNReal _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.verificationFromShiftedBudget
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (δ q : ℝ)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) (hEll : AdmissibleRateFamily X δ ell)
    (v : ℝ → ℝ) (hval : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (ell x) = v x)
    (hzero : ContinuousWithinAt v (Ici 0) 0)
    (hcont : ContinuousOn v (Ioi 0))
    (hbudget : ∀ x ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ l : ℝ≥0 → Ω → ℝ,
      AdmissibleRate X x δ l → strategyValue X q x δ l ≤ v (x+ε)) :
    ∀ x ≥ (0 : ℝ), v x = optimalValue X q δ x  := by sorry
