-- Prove2me | Theorems.hex_89.hex_8b.Thm_KLP2012_Bridges_translateGenerator
-- name    : KLP2012.Bridges.translateGenerator
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:00:05.940946+00:00
-- url     : https://prove2.me/theorems/898b6aba-939e-50b8-8b2d-0b6eb70cada5
-- title:
--   The Lévy generator commutes with translation
-- statement:
--   Derivative jets and jump increments agree exactly under the reserve translation.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.translateGenerator {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q b s : ℝ) (f : ℝ → ℝ) :
    let g := fun z=>f (z-b)
    (L.GeneratorIntegrable g (b+s) ↔ L.GeneratorIntegrable f s) ∧
    discountedGenerator L q g (b+s) = discountedGenerator L q f s  := by sorry
