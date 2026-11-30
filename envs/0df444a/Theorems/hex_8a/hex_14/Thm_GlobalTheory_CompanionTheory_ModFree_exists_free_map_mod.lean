-- Prove2me | Theorems.hex_8a.hex_14.Thm_GlobalTheory_CompanionTheory_ModFree_exists_free_map_mod
-- name    : GlobalTheory.CompanionTheory.ModFree.exists_free_map_mod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:16:12.93665+00:00
-- url     : https://prove2.me/theorems/8a14fe76-74cf-5277-9765-7153e4007411
-- title:
--   Mod Free: exists free map mod
-- statement:
--   The Mod Free construction uses the exists free map mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProjectiveModuleModNBasis.lean#L52-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProjectiveModuleModNBasis.lean#L52-L95

import Mathlib
import Definitions.hex_c8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsPrincipalIdealRingLoc
import Definitions.hex_7c.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModuleModNBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModFree
open NumberField Module
open scoped nonZeroDivisors TensorProduct

theorem GlobalTheory.CompanionTheory.ModFree.exists_free_map_mod (E : Type) [Field E] [NumberField E] (M : Type) [AddCommGroup M]
    [Module (𝓞 E) M] : Module.Finite (𝓞 E) M → Module.Projective (𝓞 E) M →
    ∀ (n N : ℕ), Module.finrank (𝓞 E) M = n → 0 < N →
    ∃ φ : (Fin n → 𝓞 E) →ₗ[𝓞 E] M, (∀ m, ∃ x b, m = φ x + N • b) ∧
      ∀ x b, φ x = N • b → ∃ x', x = N • x' := by sorry
