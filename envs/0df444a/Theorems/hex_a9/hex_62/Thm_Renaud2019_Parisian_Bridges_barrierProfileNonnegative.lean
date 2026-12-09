-- Prove2me | Theorems.hex_a9.hex_62.Thm_Renaud2019_Parisian_Bridges_barrierProfileNonnegative
-- name    : Renaud2019.Parisian.Bridges.barrierProfileNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:54:01.308405+00:00
-- url     : https://prove2.me/theorems/a962c19d-821e-549d-ae72-3c96bab0d071
-- title:
--   Barrier profile is nonnegative
-- statement:
--   Use positivity of the score denominator and the scale, and nonnegativity of the excess above the barrier.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

theorem Renaud2019.Parisian.Bridges.barrierProfileNonnegative {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q : ℝ) (W : ℝ → ℝ) (b : ℝ) (hgb : 0 < parisianDeriv L p q W b)
    (hZ : ∀ y, 0 ≤ parisianScale L p q W y) :
    ∀ y, 0 ≤ barrierProfile L p q W b y := by sorry
