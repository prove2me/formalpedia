-- Prove2me | Theorems.hex_9b.hex_fb.Thm_GlobalTheory_GenericFreeness_HasBasisAway_free_of_isLocalizedModule
-- name    : GlobalTheory.GenericFreeness.HasBasisAway.free_of_isLocalizedModule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:40:38.765619+00:00
-- url     : https://prove2.me/theorems/9bfb4bb5-0060-5db4-9a8f-a908b25ec145
-- title:
--   Has Basis Away: free of is Localized Module
-- statement:
--   The Has Basis Away construction uses the free of is Localized Module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L164-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPowSmulMemRangeOfSurjectiveBaseChange.lean#L164-L171

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {X : Type*} [AddCommGroup X] [Module R X]

theorem GlobalTheory.GenericFreeness.HasBasisAway.free_of_isLocalizedModule {a : R}
    (h : HasBasisAway a (⊥ : Submodule R M) ⊤) (S : Submonoid R) (ha : a ∈ S)
    (Rₛ : Type*) [CommRing Rₛ] [Algebra R Rₛ] [IsLocalization S Rₛ]
    {Mₛ : Type*} [AddCommGroup Mₛ] [Module R Mₛ] [Module Rₛ Mₛ] [IsScalarTower R Rₛ Mₛ]
    (f : M →ₗ[R] Mₛ) [IsLocalizedModule S f] : Module.Free Rₛ Mₛ := by sorry
