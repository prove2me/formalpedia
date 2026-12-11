-- Prove2me | Theorems.hex_ca.hex_f3.Thm_Loeffen2008_Bridges_generatorDomainOfRegularity
-- name    : Loeffen2008.Bridges.generatorDomainOfRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:56:38.426319+00:00
-- url     : https://prove2.me/theorems/caf3632a-bf8d-5c52-bdaa-d8e6b801ef23
-- title:
--   Generator integrability for locally smooth killed candidates
-- statement:
--   Local differentiability of the appropriate order, continuity on the nonnegative half-line, and zero payoff on negative reserves give the exact Lévy generator domain.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

theorem Loeffen2008.Bridges.generatorDomainOfRegularity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (hz : ∀ x < 0, f x = 0)
    (hc : ContinuousOn f (Ici 0))
    (hreg : ContDiffOn ℝ 1 f (Ioi 0) ∧ (¬ X.BoundedVariation → ContDiffOn ℝ 2 f (Ioi 0))) :
    ∀ x > 0, X.GeneratorIntegrable f x := by sorry
