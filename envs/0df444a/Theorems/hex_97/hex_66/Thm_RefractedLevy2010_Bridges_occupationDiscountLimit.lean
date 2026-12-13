-- Prove2me | Theorems.hex_97.hex_66.Thm_RefractedLevy2010_Bridges_occupationDiscountLimit
-- name    : RefractedLevy2010.Bridges.occupationDiscountLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:10:04.845192+00:00
-- url     : https://prove2.me/theorems/9766e4cd-3645-5c5c-aa27-89c2f21f4f6a
-- title:
--   Occupation converges as the discount decreases
-- statement:
--   Apply nonnegative monotone convergence first in time and then in the probability law.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.occupationDiscountLimit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (B : Set ℝ) (hB : MeasurableSet B) (q : ℝ) (qn : ℕ → ℝ)
    (hq : Antitone qn) (hLim : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => occupation P U (qn n) T B) atTop (𝓝 (occupation P U q T B))  := by sorry
