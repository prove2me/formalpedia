-- Prove2me | Theorems.hex_4e.hex_e7.Thm_GlobalTheory_CompanionTheory_LocHom_isLocalizedModule_of_retract
-- name    : GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_of_retract
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:00:16.333741+00:00
-- url     : https://prove2.me/theorems/4ee73080-7af2-4643-88dc-c82e74ee1ade
-- title:
--   Loc Hom: is Localized Module of retract
-- statement:
--   The Loc Hom construction uses the is Localized Module of retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizedModuleBaseChange.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LocalizedModuleBaseChange.lean#L7-L40

import Mathlib
import Definitions.hex_4e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHom
variable {R : Type*} [CommRing R]

theorem GlobalTheory.CompanionTheory.LocHom.isLocalizedModule_of_retract {M M' N N' : Type*} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup N] [AddCommGroup N'] [Module R M] [Module R M'] [Module R N] [Module R N']
    (S : Submonoid R) (g : M →ₗ[R] M') (h : N →ₗ[R] N') [IsLocalizedModule S h]
    (i : M →ₗ[R] N) (j : N →ₗ[R] M) (i' : M' →ₗ[R] N') (j' : N' →ₗ[R] M')
    (hji : ∀ x, j (i x) = x) (hji' : ∀ x, j' (i' x) = x)
    (hi : ∀ x, h (i x) = i' (g x)) (hj : ∀ y, g (j y) = j' (h y)) :
    IsLocalizedModule S g := by sorry
