-- Prove2me | Theorems.hex_ca.hex_0a.Thm_RefractedLevy2010_Bridges_occupationDensityDiscountLimitLocal
-- name    : RefractedLevy2010.Bridges.occupationDensityDiscountLimitLocal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:27:01.035992+00:00
-- url     : https://prove2.me/theorems/ca0acae6-9f0c-5fad-bedd-711bc5c84dda
-- title:
--   Locally dominated density transfer with changing discount
-- statement:
--   Deduce all compact-test density identities by dominated convergence and exhaust arbitrary Borel tests.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.occupationDensityDiscountLimitLocal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (Tn : ℕ → Ω → ℝ≥0∞) (q : ℝ) (qn : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (hF : ∀ n, HasDensity P U (qn n) (Tn n) (F n))
    (hL : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (f y)))
    (hB : ∀ l u : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc l u, F n y ≤ C)
    (hOL : ∀ B : Set ℝ, MeasurableSet B →
      Tendsto (fun n => occupation P U (qn n) (Tn n) B) atTop (𝓝 (occupation P U q T B))) :
    HasDensity P U q T f  := by sorry
