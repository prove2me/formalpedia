-- Prove2me | Theorems.hex_9c.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_Basis_exists_spanning
-- name    : GlobalTheory.CompanionTheory.Ar.Basis.exists_spanning
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:19.596899+00:00
-- url     : https://prove2.me/theorems/9c594590-ef61-4337-a152-406c50d9f21f
-- title:
--   Basis: exists spanning
-- statement:
--   The Basis construction uses the exists spanning property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L176-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrincipalExtensionProjectiveModule.lean#L176-L203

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

theorem GlobalTheory.CompanionTheory.Ar.Basis.exists_spanning {R R' B B' ι : Type} [CommRing R] [CommRing R'] [IsDomain R']
    [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R' B'] [Module.IsTorsionFree R' B']
    (φ : R →+* R') (I : ι → Ideal R) (b : ∀ i, I i →ₗ[R] B)
    (hsup : ⨆ i, LinearMap.range (b i) = ⊤) (io : B →ₛₗ[φ] B')
    (hspan : Submodule.span R' (Set.range io) = ⊤) (y : ι → R') (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i, (I i).map φ = Ideal.span {y i}) :
    ∃ e : ι → B', Submodule.span R' (Set.range e) = ⊤ := by sorry
