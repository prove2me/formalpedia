-- Prove2me | Theorems.hex_d5.hex_1d.Thm_GlobalTheory_exists_schwartz_bump_of_proper_onto_open
-- name    : GlobalTheory.exists_schwartz_bump_of_proper_onto_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:26:10.373037+00:00
-- url     : https://prove2.me/theorems/d51d8b6b-cccf-5da1-8d8e-ef0122a7e262
-- title:
--   Global Theory: exists schwartz bump of proper onto open
-- statement:
--   The Global Theory construction uses the exists schwartz bump of proper onto open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperMapBumpFunctionExists.lean#L7-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperMapBumpFunctionExists.lean#L7-L54

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperMapBumpFunctionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric
open GlobalTheory

theorem GlobalTheory.exists_schwartz_bump_of_proper_onto_open :
    ∀ {P U : Type} [TopologicalSpace P] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (π : P → U), Continuous π → ∀ (W' : Set U), IsOpen W' →
    (∀ S : Set U, IsCompact S → S ⊆ W' → IsCompact (π ⁻¹' S)) → ∀ (p₀ : P), π p₀ ∈ W' →
    ∀ (O : Set P), IsOpen O → π ⁻¹' {π p₀} ⊆ O →
    ∃ (φ : SchwartzMap U ℂ) (C : Set P), (∀ x, (φ x).im = 0 ∧ 0 ≤ (φ x).re) ∧ 0 < (φ (π p₀)).re ∧ IsCompact C ∧ C ⊆ O ∧
      ∀ p ∉ C, φ (π p) = 0 := by sorry
