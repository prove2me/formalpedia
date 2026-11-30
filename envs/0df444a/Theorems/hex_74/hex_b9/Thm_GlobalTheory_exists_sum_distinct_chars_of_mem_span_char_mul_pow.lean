-- Prove2me | Theorems.hex_74.hex_b9.Thm_GlobalTheory_exists_sum_distinct_chars_of_mem_span_char_mul_pow
-- name    : GlobalTheory.exists_sum_distinct_chars_of_mem_span_char_mul_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:28.72217+00:00
-- url     : https://prove2.me/theorems/74b9f245-639a-4740-90fe-468fbd7ee06e
-- title:
--   Global Theory: exists sum distinct chars of mem span char mul pow
-- statement:
--   The Global Theory construction uses the exists sum distinct chars of mem span char mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeFunctionCharacterExpansion.lean#L5-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeFunctionCharacterExpansion.lean#L5-L32

import Mathlib
import Definitions.hex_dd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFunctionCharacterExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_sum_distinct_chars_of_mem_span_char_mul_pow
    (G : Type) [Monoid G] (L : G → ℂ) (f : G → ℂ)
    (hf : f ∈ Submodule.span ℂ (Set.range fun p : (G →* ℂˣ) × ℕ =>
      fun s : G => ((p.1 s : ℂˣ) : ℂ) * L s ^ p.2)) :
    ∃ (N K : ℕ) (χ : Fin N → G →* ℂˣ) (c : Fin N → Fin (K + 1) → ℂ),
      Function.Injective χ ∧
        ∀ t, f t = ∑ i, ∑ k, c i k * ((χ i t : ℂˣ) : ℂ) * L t ^ (k : ℕ) := by sorry
