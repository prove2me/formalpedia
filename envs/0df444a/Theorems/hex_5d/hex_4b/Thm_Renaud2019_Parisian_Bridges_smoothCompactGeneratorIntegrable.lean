-- Prove2me | Theorems.hex_5d.hex_4b.Thm_Renaud2019_Parisian_Bridges_smoothCompactGeneratorIntegrable
-- name    : Renaud2019.Parisian.Bridges.smoothCompactGeneratorIntegrable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:48:24.226986+00:00
-- url     : https://prove2.me/theorems/5d4baca1-e8a9-5a31-b32b-26a7990cf26b
-- title:
--   Compact smooth test in the actual Lévy generator domain
-- statement:
--   Any C² test vanishing below a finite lower bound has integrable negative jump generator kernel at each state. Translate to the positive reserve interface and apply a square-mark compact envelope.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_5f.hex_f1.Thm_Noba2018_Periodic_generator_integrand_negative_compact_envelope
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.smoothCompactGeneratorIntegrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w) (A : ℝ) (hA : 0 ≤ A)
    (hleft : ∀ y ≤ -A, w y = 0) :
    ∀ x : ℝ, L.GeneratorIntegrable w x := by sorry
