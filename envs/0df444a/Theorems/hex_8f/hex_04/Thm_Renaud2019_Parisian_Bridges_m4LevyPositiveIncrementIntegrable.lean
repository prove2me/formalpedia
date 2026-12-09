-- Prove2me | Theorems.hex_8f.hex_04.Thm_Renaud2019_Parisian_Bridges_m4LevyPositiveIncrementIntegrable
-- name    : Renaud2019.Parisian.Bridges.m4LevyPositiveIncrementIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:50:08.754672+00:00
-- url     : https://prove2.me/theorems/8f04de17-4e99-598c-9001-02a96915dca9
-- title:
--   The positive part of one Lévy increment is integrable
-- statement:
--   Bound the positive part using the exponential moment at a positive Laplace parameter.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Bellman finiteness needs only the positive increment moment, which
follows from the Lévy exponential moment without any first-moment
assumption on the total increment. -/

theorem Renaud2019.Parisian.Bridges.m4LevyPositiveIncrementIntegrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (h : ℝ≥0) :
    (∫⁻ ω, ENNReal.ofReal (max 0 (L.X h ω)) ∂P) < ⊤ := by sorry
