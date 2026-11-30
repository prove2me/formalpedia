-- Prove2me | Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
-- name    : GlobalTheory.CompanionTheory.Ar.LieTangent.valAt_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:49:04.407806+00:00
-- url     : https://prove2.me/theorems/8abc427e-3be2-4ca0-ab77-bb7e3fe655cb
-- title:
--   Lie Tangent: val At unique
-- statement:
--   The Lie Tangent construction uses the val At unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean#L352-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean#L352-L356

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open LieTangent
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
open GlobalTheory.CompanionTheory.Ar.LieTangent
open LieInh
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem GlobalTheory.CompanionTheory.Ar.LieTangent.valAt_unique (hξ : IsCptGen ξ) {z : Spec (CommRingCat.of R) ⟶ X} {a : Ω} {r r' : R}
    (h : Ar.ValAt ξ z a r) (h' : Ar.ValAt ξ z a r') : r = r' := by sorry
