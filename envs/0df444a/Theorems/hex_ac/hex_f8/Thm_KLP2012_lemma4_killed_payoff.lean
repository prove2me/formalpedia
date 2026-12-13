-- Prove2me | Theorems.hex_ac.hex_f8.Thm_KLP2012_lemma4_killed_payoff
-- name    : KLP2012.lemma4_killed_payoff
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:48:37.591899+00:00
-- url     : https://prove2.me/theorems/acf8a66c-ee43-57a7-ab87-9af8ff96c9d4
-- title:
--   Lemma 4: stochastic verification with the killed payoff
-- statement:
--   Apply the HJB generator to the candidate payoff killed on negative reserves, exactly as for a strategy value. The old formulation allowed an unconstrained extension below zero, which can change the jump generator without changing any nonnegative-reserve payoff. For example a smooth initial mixture of zero payouts and a constant-rate strategy below a compact reserve level, with exponential claims and a very negative extension, can satisfy that old HJB while being strictly suboptimal.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363, verification lemma.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.lemma4_killed_payoff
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
    ∀ x ≥ (0 : ℝ), v x = optimalValue X q δ x := by sorry
