-- Prove2me | Theorems.hex_5a.hex_44.Thm_GlobalTheory_T_function_field_class_group_powers
-- name    : GlobalTheory.T.function_field_class_group_powers
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:26:08.125023+00:00
-- url     : https://prove2.me/theorems/5a445055-c481-5a89-975a-308f2555afbc
-- title:
--   T: function field class group powers
-- statement:
--   The T construction uses the function field class group powers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FunctionFieldClassGroupPowersStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FunctionFieldClassGroupPowersStatement.lean#L5-L6

import Mathlib
import Definitions.hex_cd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FunctionFieldClassGroupPowers
import Definitions.hex_00.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FunctionFieldClassGroupPowersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.function_field_class_group_powers : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A] [Module.Free k[X] A] (N : ℕ), 2 ≤ N → ∀ P₀ : Ideal A, P₀.IsMaximal → ∀ h₀ : P₀ ∈ nonZeroDivisors (Ideal A), ∃ a : A, a ≠ 0 ∧ ∀ P : Ideal A, P.IsMaximal → a ∉ P → ∀ h : P ∈ nonZeroDivisors (Ideal A), ∃ d : ClassGroup A, ClassGroup.mk0 ⟨P, h⟩ = ClassGroup.mk0 ⟨P₀, h₀⟩ * d ^ N := by sorry
