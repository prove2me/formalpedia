-- Prove2me | Theorems.hex_8b.hex_f8.Thm_GlobalTheory_T_proper_map_bump_function_exists
-- name    : GlobalTheory.T.proper_map_bump_function_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:27.873739+00:00
-- url     : https://prove2.me/theorems/8bf8a2e0-3ef9-425d-ac9f-18e57fc5c547
-- title:
--   T: proper map bump function exists
-- statement:
--   The T construction uses the proper map bump function exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperMapBumpFunctionExistsStatement.lean#L5-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProperMapBumpFunctionExistsStatement.lean#L5-L11

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperMapBumpFunctionExists
import Mathlib
import Definitions.hex_64.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperMapBumpFunctionExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.proper_map_bump_function_exists : ∀ {P U : Type} [TopologicalSpace P] [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (π : P → U), Continuous π → ∀ (W' : Set U), IsOpen W' →
    (∀ S : Set U, IsCompact S → S ⊆ W' → IsCompact (π ⁻¹' S)) → ∀ (p₀ : P), π p₀ ∈ W' →
    ∀ (O : Set P), IsOpen O → π ⁻¹' {π p₀} ⊆ O →
    ∃ (φ : SchwartzMap U ℂ) (C : Set P), (∀ x, (φ x).im = 0 ∧ 0 ≤ (φ x).re) ∧ 0 < (φ (π p₀)).re ∧ IsCompact C ∧ C ⊆ O ∧
      ∀ p ∉ C, φ (π p) = 0 := by sorry
