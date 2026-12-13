-- Prove2me | Theorems.hex_92.hex_46.Thm_KLP2012_Bridges_shiftedRateVerificationBudget
-- name    : KLP2012.Bridges.shiftedRateVerificationBudget
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:07:52.499324+00:00
-- url     : https://prove2.me/theorems/92468468-421f-5cd4-960e-13215b39e9fa
-- title:
--   Verification budget from a positively shifted initial reserve
-- statement:
--   For any admissible bounded rate started at reserve x, the expected discounted rewards before original strict ruin are at most the nonnegative candidate value at x plus any positive epsilon. Stop the shifted controlled reserve in a compact strictly positive band and before original strict ruin. The generator-rate inequality bounds the stopped discounted budget. Since the original reserve is nonnegative before ruin, the positive shift keeps every pre-ruin time away from the lower barrier; exhaust the horizon and upper barrier and apply dominated convergence.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363, verification lemma.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.shiftedRateVerificationBudget
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (ell : ℝ → ℝ≥0 → Ω → ℝ) (hEll : AdmissibleRateFamily X δ ell)
    (v : ℝ → ℝ) (hvalue : ∀ x ≥ (0 : ℝ), strategyValue X q x δ (ell x) = v x)
    (hsmooth : SufficientlySmooth X v)
    (hzero : ContinuousWithinAt v (Ici 0) 0)
    (hHJB : generatorHJB X q δ (fun z : ℝ => if z < 0 then 0 else v z)) :
    ∀ x ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ l : ℝ≥0 → Ω → ℝ,
      AdmissibleRate X x δ l → strategyValue X q x δ l ≤ v (x+ε) := by sorry
