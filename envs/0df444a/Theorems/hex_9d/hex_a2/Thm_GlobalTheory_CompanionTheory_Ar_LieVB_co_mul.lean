-- Prove2me | Theorems.hex_9d.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_mul
-- name    : GlobalTheory.CompanionTheory.Ar.LieVB.co_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:06:54.660073+00:00
-- url     : https://prove2.me/theorems/9da2aa53-ed3d-4e97-942b-349cde5fb296
-- title:
--   Lie VB: co mul
-- statement:
--   The Lie VB construction uses the co mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L265-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L265-L297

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
variable {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B}

theorem GlobalTheory.CompanionTheory.Ar.LieVB.co_mul (hc : IsChart J J₀) (hε : IsUnitIn J x ε) {v v' : LieEx.ob x T ⟶ G} {y y' : Fin g → T}
    (hv : LieEx.zsec x ≫ v = 1) (hv' : LieEx.zsec x ≫ v' = 1)
    (h : Co A J ε w v y) (h' : Co A J ε w v' y') : Co A J ε w (v * v') (y + y') := by sorry
