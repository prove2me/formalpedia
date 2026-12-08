-- Prove2me | Theorems.hex_73.hex_68.Thm_Noba2018_Periodic_Bridges_discountedGeneratorZeroPast
-- name    : Noba2018.Periodic.Bridges.discountedGeneratorZeroPast
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:32:36.181767+00:00
-- url     : https://prove2.me/theorems/7368b00b-9441-57e5-92a4-2c22728d7aca
-- title:
--   Vanishing generator for a zero jet with zero past
-- statement:
--   Every negative jump is in the zero region and the local derivative terms vanish.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.discountedGeneratorZeroPast {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q x : ℝ)
    (f : ℝ → ℝ) (hf : ∀ y ≤ x, f y = 0)
    (h1 : deriv f x = 0) (h2 : L.σ = 0 ∨ iteratedDeriv 2 f x = 0) :
    L.GeneratorIntegrable f x ∧ discountedGenerator L q f x = 0 := by sorry
