-- Prove2me | Theorems.hex_88.hex_b1.Thm_GlobalTheory_exists_primitive_element_of_isAlgebraic_fin
-- name    : GlobalTheory.exists_primitive_element_of_isAlgebraic_fin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:12.002912+00:00
-- url     : https://prove2.me/theorems/88b11bd0-b40c-451c-92c7-8d4d864cbbbc
-- title:
--   Global Theory: exists primitive element of is Algebraic fin
-- statement:
--   The Global Theory construction uses the exists primitive element of is Algebraic fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementFiniteAlgebraic.lean#L6-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveElementFiniteAlgebraic.lean#L6-L23

import Mathlib
import Definitions.hex_e4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveElementFiniteAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.exists_primitive_element_of_isAlgebraic_fin (K C : Type) [Field K] [CharZero K]
    [Field C] [Algebra K C] (m : ℕ) (a : Fin m → C) (ha : ∀ j, IsAlgebraic K (a j)) :
    ∃ α : C, IsAlgebraic K α ∧ ∀ j, a j ∈ IntermediateField.adjoin K {α} := by sorry
