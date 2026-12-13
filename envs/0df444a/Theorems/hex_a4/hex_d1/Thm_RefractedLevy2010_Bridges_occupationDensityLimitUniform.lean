-- Prove2me | Theorems.hex_a4.hex_d1.Thm_RefractedLevy2010_Bridges_occupationDensityLimitUniform
-- name    : RefractedLevy2010.Bridges.occupationDensityLimitUniform
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:14:43.201547+00:00
-- url     : https://prove2.me/theorems/a4d1be6f-5714-5024-9e6e-a16abe62ebcf
-- title:
--   Uniformly bounded occupation kernels identify the limiting occupation density
-- statement:
--   Apply dominated convergence to bounded Borel tests and exhaust general sets using their occupation measures.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.occupationDensityLimitUniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (Tn : ℕ → Ω → ℝ≥0∞) (q : ℝ)
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (hF : ∀ n, HasDensity P U q (Tn n) (F n))
    (hL : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hB : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y, F n y ≤ C)
    (hOL : ∀ B : Set ℝ, MeasurableSet B →
      Tendsto (fun n => occupation P U q (Tn n) B) atTop (𝓝 (occupation P U q T B))) :
    HasDensity P U q T f  := by sorry
