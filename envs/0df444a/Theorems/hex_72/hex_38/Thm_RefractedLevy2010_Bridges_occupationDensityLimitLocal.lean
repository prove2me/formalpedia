-- Prove2me | Theorems.hex_72.hex_38.Thm_RefractedLevy2010_Bridges_occupationDensityLimitLocal
-- name    : RefractedLevy2010.Bridges.occupationDensityLimitLocal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:21:53.593895+00:00
-- url     : https://prove2.me/theorems/7238c9a9-5b69-5c2c-9901-2412037c5ad5
-- title:
--   Locally dominated densities identify the limiting occupation measure
-- statement:
--   Use dominated convergence on bounded Borel sets and exhaust the line to obtain exact density equality.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.occupationDensityLimitLocal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (Tn : ℕ → Ω → ℝ≥0∞) (q : ℝ)
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (hF : ∀ n, HasDensity P U q (Tn n) (F n))
    (hL : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hB : ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u, F n y ≤ C)
    (hOL : ∀ B : Set ℝ, MeasurableSet B →
      Tendsto (fun n => occupation P U q (Tn n) B) atTop (𝓝 (occupation P U q T B))) :
    HasDensity P U q T f  := by sorry
