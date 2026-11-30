-- Prove2me | Theorems.hex_c6.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Basis_exists_image_element
-- name    : GlobalTheory.CompanionTheory.Ar.Basis.exists_image_element
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:25.732806+00:00
-- url     : https://prove2.me/theorems/c6b9eb51-8c09-436f-8838-9813b66b89d0
-- title:
--   Basis: exists image element
-- statement:
--   The Basis construction uses the exists image element property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L152-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L152-L174

import Mathlib
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
import Definitions.hex_d3.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrincipalExtensionProjectiveModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Basis

theorem GlobalTheory.CompanionTheory.Ar.Basis.exists_image_element {R R' B B' : Type} [CommRing R] [CommRing R'] [AddCommGroup B]
    [Module R B] [AddCommGroup B'] [Module R' B'] (φ : R →+* R') (I : Ideal R) (b : I →ₗ[R] B)
    (io : B →ₛₗ[φ] B') (x : R') (hx : x ∈ I.map φ) :
    ∃ e : B', ∀ a : I, φ a • e = x • io (b a) := by sorry
