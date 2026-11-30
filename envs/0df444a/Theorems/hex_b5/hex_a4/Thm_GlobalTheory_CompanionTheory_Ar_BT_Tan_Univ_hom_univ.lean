-- Prove2me | Theorems.hex_b5.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_Univ_hom_univ
-- name    : GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.hom_univ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:36:59.833674+00:00
-- url     : https://prove2.me/theorems/b5a412f4-e8f0-5947-8925-97056db2dfaf
-- title:
--   Univ: hom univ
-- statement:
--   The Univ construction uses the hom univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean#L294-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DualLatticePointUniversal.lean#L294-L301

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
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {R : Type} [CommRing R]
  {x : Spec (CommRingCat.of R) ⟶ S} {L : Type} [AddCommGroup L] [Module R L]
variable {J : Type} [Fintype J]
variable {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]

theorem GlobalTheory.CompanionTheory.Ar.BT.Tan.Univ.hom_univ (M : LieModel G x L) (e : J → L) (w : J → Module.Dual R L) (φ : Module.Dual R L →ₗ[R] V) :
    hom x φ ≫ univ M e w = ∏ k, hom x (LinearMap.toSpanSingleton R V (φ (w k))) ≫ M.pt (e k) := by sorry
