-- Prove2me | Theorems.hex_b4.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_point_eq__58c8398f18c5
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_LieVB_point_eq__58c8398f18c5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:29:06.602117+00:00
-- url     : https://prove2.me/theorems/b4c376d8-242d-42d2-88ce-8b30f5169140
-- title:
--   P2 M Global Theory Companion Theory Ar Lie VB point eq  58c8398f18c5: P2 M Global Theory Companion Theory Ar Lie VB point eq  58c8398f18c5
-- statement:
--   The P2 M Global Theory Companion Theory Ar Lie VB point eq  58c8398f18c5 construction uses the P2 M Global Theory Companion Theory Ar Lie VB point eq  58c8398f18c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L124-L127

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]

theorem P2M_GlobalTheory_CompanionTheory_Ar_LieVB_point_eq__58c8398f18c5 (hc : IsChart J J₀) (hε : IsUnitIn J x ε) :
    x = Spec.map (CommRingCat.ofHom (ε.comp (algebraMap A B))) ≫ J₀ := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«LieVB».«point_eq'» := P2M_GlobalTheory_CompanionTheory_Ar_LieVB_point_eq__58c8398f18c5
