-- Prove2me | Theorems.hex_4a.hex_71.Thm_GlobalTheory_T_character_mod_prime_pow_kernel_generator
-- name    : GlobalTheory.T.character_mod_prime_pow_kernel_generator
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:41:55.579037+00:00
-- url     : https://prove2.me/theorems/4a718ab0-72b8-5e2f-8ff4-389b2d7987ee
-- title:
--   T: character mod prime pow kernel generator
-- statement:
--   The T construction uses the character mod prime pow kernel generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterModPrimePowKernelGeneratorStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterModPrimePowKernelGeneratorStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterModPrimePowKernelGenerator
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_3f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterModPrimePowKernelGeneratorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.character_mod_prime_pow_kernel_generator : ∀ (G : Type) [Group G] (p r : ℕ) (a : G → ℤ), p.Prime → (∀ σ τ, (p : ℤ) ^ r ∣ a (σ * τ) - a σ - a τ) → (∃ σ, ¬ (p : ℤ) ^ r ∣ a σ) → ∃ (J : Subgroup G) (_ : J.Normal) (σ₁ : G) (c : ℤ), (∀ σ, σ ∈ J ↔ (p : ℤ) ^ r ∣ a σ) ∧ c * (p : ℤ) ^ r = (J.index : ℤ) * a σ₁ ∧ ¬ (p : ℤ) ∣ c := by sorry
