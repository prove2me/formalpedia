-- Prove2me | Theorems.hex_c2.hex_26.Thm_RefractedLevy2010_Bridges_genericTwoSidedClockLimits
-- name    : RefractedLevy2010.Bridges.genericTwoSidedClockLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:46.334989+00:00
-- url     : https://prove2.me/theorems/c2267cbb-6053-580c-b174-0503345d7604
-- title:
--   Both strict clocks converge at generic levels under compact uniform approximation
-- statement:
--   Both strict clocks converge at generic levels under compact uniform approximation.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.genericTwoSidedClockLimits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hU : ∀ a,AEMeasurable (upper U a) P) (hL : ∀ l,AEMeasurable (lower U l) P)
    (hlim : UniformOnCompacts P Un U) :
    ∃ Bₗ Bᵤ : Set ℝ, Bₗ.Countable ∧ Bᵤ.Countable ∧
      ∀ l ∉ Bₗ, ∀ a ∉ Bᵤ, ∀ᵐ ω ∂P,
        Tendsto (fun n => lower (Un n) l ω) atTop (𝓝 (lower U l ω)) ∧
        Tendsto (fun n => upper (Un n) a ω) atTop (𝓝 (upper U a ω))  := by sorry
