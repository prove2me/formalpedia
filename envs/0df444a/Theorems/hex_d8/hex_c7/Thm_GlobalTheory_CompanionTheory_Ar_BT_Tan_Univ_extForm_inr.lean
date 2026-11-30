-- Prove2me | Theorems.hex_d8.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_extForm_inr
-- name    : GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.extForm_inr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:37:30.019311+00:00
-- url     : https://prove2.me/theorems/d8c7ba83-29bd-50dc-82db-7902fe992d1e
-- title:
--   Univ: ext Form inr
-- statement:
--   The Univ construction uses the ext Form inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean#L226-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean#L226-L234

import Mathlib
import Definitions.hex_2f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerRingInjective
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_59.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualLatticePointUniversal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.BT.Tan
variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
  {L L' : Type} [AddCommGroup L] [Module R L]
  [AddCommGroup L'] [Module (TrivSqZeroExt R V) L'] [Module R L'] [IsScalarTower R (TrivSqZeroExt R V) L']
  {β : L →ₗ[R] L'} {J : Type} [Fintype J] {e : J → L} {w : J → Module.Dual R L}

theorem GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.extForm_inr (hβ : IsBaseChange (TrivSqZeroExt R V) β) (he : ∀ y, ∑ k, w k y • e k = y)
    (φ : Module.Dual R L →ₗ[R] V) (f : Module.Dual R L) :
    extForm hβ f (∑ k, (TrivSqZeroExt.inr (φ (w k)) : TrivSqZeroExt R V) • β (e k)) =
      TrivSqZeroExt.inr (φ f) := by sorry
