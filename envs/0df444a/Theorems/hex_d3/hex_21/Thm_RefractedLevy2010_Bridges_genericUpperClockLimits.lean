-- Prove2me | Theorems.hex_d3.hex_21.Thm_RefractedLevy2010_Bridges_genericUpperClockLimits
-- name    : RefractedLevy2010.Bridges.genericUpperClockLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:40.589147+00:00
-- url     : https://prove2.me/theorems/d32161ca-6839-5e10-891a-655d0e495d9f
-- title:
--   Upper passage clocks converge outside a countable set of barriers
-- statement:
--   Upper passage clocks converge outside a countable set of barriers.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.genericUpperClockLimits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (Un : ℕ → ℝ≥0 → Ω → ℝ)
    (hU : ∀ a, AEMeasurable (upper U a) P) (hlim : UniformOnCompacts P Un U) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ a ∉ bad,
      ∀ᵐ ω ∂P, Tendsto (fun n => upper (Un n) a ω) atTop (𝓝 (upper U a ω))  := by sorry
