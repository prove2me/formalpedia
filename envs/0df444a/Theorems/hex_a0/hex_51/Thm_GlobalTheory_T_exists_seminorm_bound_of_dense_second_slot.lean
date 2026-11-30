-- Prove2me | Theorems.hex_a0.hex_51.Thm_GlobalTheory_T_exists_seminorm_bound_of_dense_second_slot
-- name    : GlobalTheory.T.exists_seminorm_bound_of_dense_second_slot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T12:30:49.888669+00:00
-- url     : https://prove2.me/theorems/a0513b59-66d5-5729-9a35-6bcf33f1ec8c
-- title:
--   T: exists seminorm bound of dense second slot
-- statement:
--   The T construction uses the exists seminorm bound of dense second slot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BilinearBoundOfDenseSecondSlotStatement.lean#L5-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BilinearBoundOfDenseSecondSlotStatement.lean#L5-L14

import Mathlib
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BilinearBoundOfDenseSecondSlot
import Mathlib
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BilinearBoundOfDenseSecondSlotStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_seminorm_bound_of_dense_second_slot : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E] [T2Space E]
    {p : ℕ → Seminorm ℂ E}, WithSeminorms p →
    ∀ {X₁ X₂ : Type} [AddCommGroup X₁] [Module ℂ X₁] [AddCommGroup X₂] [Module ℂ X₂]
    (j₁ : X₁ →ₗ[ℂ] E) (j₂ : X₂ →ₗ[ℂ] E), Function.Injective j₁ → IsClosed (Set.range j₁) →
    ∀ (D₂ : Submodule ℂ X₂), (∀ x, j₂ x ∈ closure (j₂ '' (D₂ : Set X₂))) →
    ∀ (F : X₁ →ₗ[ℂ] X₂ →ₗ[ℂ] E),
    (∀ w i, ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ b, p i (F w b) ≤ q (j₂ b)) →
    (∀ a ∈ D₂, ∀ i, ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ w, p i (F w a) ≤ q (j₁ w)) →
    ∀ b i, ∃ q : Seminorm ℂ E, Continuous q ∧ ∀ w, p i (F w b) ≤ q (j₁ w) := by sorry
