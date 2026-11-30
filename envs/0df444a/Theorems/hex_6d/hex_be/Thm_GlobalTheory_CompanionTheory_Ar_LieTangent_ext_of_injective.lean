-- Prove2me | Theorems.hex_6d.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_ext_of_injective
-- name    : GlobalTheory.CompanionTheory.Ar.LieTangent.ext_of_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:07:47.474802+00:00
-- url     : https://prove2.me/theorems/6dbe61c7-bf2f-44bf-a59a-fdd397ee5a68
-- title:
--   Lie Tangent: ext of injective
-- statement:
--   The Lie Tangent construction uses the ext of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean#L141-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsExcisionNbhdAway.lean#L141-L164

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
open GlobalTheory.CompanionTheory.Ar.LieTangent
variable {R R' : Type} [CommRing R] [CommRing R']
variable {S : Scheme.{0}} {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
variable {G : Over S} [GrpObj G]

theorem GlobalTheory.CompanionTheory.Ar.LieTangent.ext_of_injective [IsLocalRing R] {φ : R →+* R'} (hφ : Function.Injective φ) {Y : Scheme.{0}}
    {v v' : Spec (CommRingCat.of R) ⟶ Y} (hc : v (IsLocalRing.closedPoint R) = v' (IsLocalRing.closedPoint R))
    (h : Spec.map (CommRingCat.ofHom φ) ≫ v = Spec.map (CommRingCat.ofHom φ) ≫ v') : v = v' := by sorry
