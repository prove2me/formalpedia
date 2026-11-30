-- Prove2me | Theorems.hex_b5.hex_bf.Thm_GlobalTheory_T_finite_type_function_character_expansion
-- name    : GlobalTheory.T.finite_type_function_character_expansion
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:23:23.224143+00:00
-- url     : https://prove2.me/theorems/b5bfecc0-6641-55d1-a5c5-00333e8d2e82
-- title:
--   T: finite type function character expansion
-- statement:
--   The T construction uses the finite type function character expansion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeFunctionCharacterExpansionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteTypeFunctionCharacterExpansionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_dd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFunctionCharacterExpansion
import Mathlib
import Definitions.hex_d4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFunctionCharacterExpansionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_type_function_character_expansion : ∀ (G : Type) [Monoid G] (L : G → ℂ) (f : G → ℂ), f ∈ Submodule.span ℂ (Set.range fun p : (G →* ℂˣ) × ℕ => fun s : G => ((p.1 s : ℂˣ) : ℂ) * L s ^ p.2) → ∃ (N K : ℕ) (χ : Fin N → G →* ℂˣ) (c : Fin N → Fin (K + 1) → ℂ), Function.Injective χ ∧ ∀ t, f t = ∑ i, ∑ k, c i k * ((χ i t : ℂˣ) : ℂ) * L t ^ (k : ℕ) := by sorry
