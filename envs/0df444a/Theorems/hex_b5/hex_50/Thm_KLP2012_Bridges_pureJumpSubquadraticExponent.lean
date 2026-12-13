-- Prove2me | Theorems.hex_b5.hex_50.Thm_KLP2012_Bridges_pureJumpSubquadraticExponent
-- name    : KLP2012.Bridges.pureJumpSubquadraticExponent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:43:59.469619+00:00
-- url     : https://prove2.me/theorems/b550b93d-904d-51ab-abfb-514ddfbb815c
-- title:
--   The pure-jump Laplace exponent is subquadratic at large positive arguments
-- statement:
--   The pure-jump Laplace exponent is subquadratic at large positive arguments.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem KLP2012.Bridges.pureJumpSubquadraticExponent {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hσ : X.σ=0) (q : ℝ) :
    Tendsto (fun θ : ℝ=>(X.ψ θ-q)/θ^2) atTop (𝓝 0)  := by sorry
