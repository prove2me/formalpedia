-- Prove2me | Theorems.hex_71.hex_7d.Thm_GlobalTheory_primaryTorsion_divisible_and_gTorsion
-- name    : GlobalTheory.primaryTorsion_divisible_and_gTorsion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:26.270045+00:00
-- url     : https://prove2.me/theorems/717d26c9-c8ae-5eb3-886d-2c23baf3e7d9
-- title:
--   Global Theory: primary Torsion divisible and g Torsion
-- statement:
--   The Global Theory construction uses the primary Torsion divisible and g Torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimaryTorsionDivisibleAndTorsionEqIdealTorsion.lean#L6-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimaryTorsionDivisibleAndTorsionEqIdealTorsion.lean#L6-L68

import Mathlib
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimaryTorsionDivisibleAndTorsionEqIdealTorsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.primaryTorsion_divisible_and_gTorsion :
    ∀ (E : Type) [Field E] [NumberField E] (M : Type) [AddCommGroup M] [Module (𝓞 E) M] (g : ℕ) (I : Ideal (𝓞 E)), g.Prime → Ideal.absNorm I = g → (g : 𝓞 E) ∉ I ^ 2 → (∀ x : M, ∃ y : M, g • y = x) → (∀ (j : ℕ) (x : M), (∀ a ∈ I ^ j, a • x = 0) → ∃ y : M, g • y = x ∧ ∀ a ∈ I ^ (j + 1), a • y = 0) ∧ (∀ (j : ℕ) (x : M), (∀ a ∈ I ^ j, a • x = 0) → g • x = 0 → ∀ a ∈ I, a • x = 0) := by sorry
