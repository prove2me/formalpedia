-- Prove2me | Theorems.hex_bd.hex_3a.Thm_Loeffen2008_Bridges_compactVerificationCandidate
-- name    : Loeffen2008.Bridges.compactVerificationCandidate
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:57:25.030511+00:00
-- url     : https://prove2.me/theorems/bd3a781d-3e90-5d1b-8b67-99a7e7c70963
-- title:
--   Compact smooth verification candidate with controlled error
-- statement:
--   On a prescribed positive reserve band, approximate an HJB supersolution by a nonnegative compact C2 candidate with arbitrarily small error in the value, dividend gradient constraint, and generator inequality.
-- source:
--   Loeffen (2008), Lemma 4; https://arxiv.org/abs/0811.1862

import Mathlib
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false
universe u

theorem Loeffen2008.Bridges.compactVerificationCandidate {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q a b : ℝ) (hq : 0 ≤ q) (ha : 0 < a) (hab : a ≤ b)
    (v : ℝ → ℝ) (hv0 : 0 ≤ v 0) (hvnegative : ∀ t < 0, v t = 0)
    (hc : ContinuousOn v (Ici 0))
    (hreg : ContDiffOn ℝ 1 v (Ioi 0) ∧ (¬ X.BoundedVariation → ContDiffOn ℝ 2 v (Ioi 0)))
    (hSup : ∀ t > 0, (X.GeneratorIntegrable v t ∧ X.generator v t ≤ q*v t) ∧ 1 ≤ deriv v t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ (∀ t, 0 ≤ g t) ∧
      ∀ y ∈ Icc a b, |g y-v y| ≤ ε ∧ 1-ε ≤ deriv g y ∧ X.generator g y ≤ q*g y+ε := by sorry
