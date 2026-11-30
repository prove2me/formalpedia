-- Prove2me | Theorems.hex_58.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_ChangeRing_stalkSpecializes_stalkClosedPointTo
-- name    : GlobalTheory.CompanionTheory.Ar.ChangeRing.stalkSpecializes_stalkClosedPointTo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:31:20.588134+00:00
-- url     : https://prove2.me/theorems/5812db2a-fcfa-4af3-8e09-664045ed686d
-- title:
--   Change Ring: stalk Specializes stalk Closed Point To
-- statement:
--   The Change Ring construction uses the stalk Specializes stalk Closed Point To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValAtCompLocalHom.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValAtCompLocalHom.lean#L20-L28

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_11.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtCompLocalHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChangeRing
variable {X : Scheme.{0}} {R R' : Type} [CommRing R] [IsLocalRing R] [CommRing R'] [IsLocalRing R']
set_option backward.isDefEq.respectTransparency false

theorem GlobalTheory.CompanionTheory.Ar.ChangeRing.stalkSpecializes_stalkClosedPointTo (ψ : R →+* R') (z : Spec (CommRingCat.of R) ⟶ X) :
    X.presheaf.stalkSpecializes (centre_specializes ψ z) ≫
        Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom ψ) ≫ z) =
      Scheme.stalkClosedPointTo z ≫ CommRingCat.ofHom ψ := by sorry
