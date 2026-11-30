-- Prove2me | Theorems.hex_84.hex_8f.Thm_dyadicScale_mono
-- name    : dyadicScale_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:03:25.492735+00:00
-- url     : https://prove2.me/theorems/848fe85c-8b48-5c61-a636-aeed44e0ced3
-- title:
--   dyadic Scale mono: dyadic Scale mono
-- statement:
--   The dyadic Scale mono construction uses the dyadic Scale mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L32-L38
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/Chaining.lean#L32-L38

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_8e.hex_5b.Def_SLT_Chaining
set_option autoImplicit false
open Set Metric Real
open scoped BigOperators
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]

theorem dyadicScale_mono {D : ℝ} (hD : 0 < D) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    dyadicScale D k₂ ≤ dyadicScale D k₁ := by sorry
