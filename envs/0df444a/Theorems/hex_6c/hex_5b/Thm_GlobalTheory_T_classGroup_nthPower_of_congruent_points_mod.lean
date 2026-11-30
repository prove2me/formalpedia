-- Prove2me | Theorems.hex_6c.hex_5b.Thm_GlobalTheory_T_classGroup_nthPower_of_congruent_points_mod
-- name    : GlobalTheory.T.classGroup_nthPower_of_congruent_points_mod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:15:07.053319+00:00
-- url     : https://prove2.me/theorems/6c5b4e61-e71b-4616-8dfe-c464070fb13e
-- title:
--   T: class Group nth Power of congruent points mod
-- statement:
--   The T construction uses the class Group nth Power of congruent points mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassGroupNthPowerOfCongruentPointsModStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ClassGroupNthPowerOfCongruentPointsModStatement.lean#L5-L6

import Mathlib
import Definitions.hex_cf.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupNthPowerOfCongruentPointsMod
import Definitions.hex_26.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupNthPowerOfCongruentPointsModStatement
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

theorem GlobalTheory.T.classGroup_nthPower_of_congruent_points_mod : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (N : ℕ), 1 ≤ N → (∀ P₀ : Ideal A, P₀.IsMaximal → ∀ h₀ : P₀ ∈ nonZeroDivisors (Ideal A), ∃ a : A, a ≠ 0 ∧ ∀ P : Ideal A, P.IsMaximal → a ∉ P → ∀ h : P ∈ nonZeroDivisors (Ideal A), ∃ d : ClassGroup A, ClassGroup.mk0 ⟨P, h⟩ = ClassGroup.mk0 ⟨P₀, h₀⟩ * d ^ N) → (∃ f : A, f ≠ 0 ∧ Module.finrank k (A ⧸ Ideal.span {f}) % N = 1 % N) → ∀ c : ClassGroup A, ∃ d, c = d ^ N := by sorry
