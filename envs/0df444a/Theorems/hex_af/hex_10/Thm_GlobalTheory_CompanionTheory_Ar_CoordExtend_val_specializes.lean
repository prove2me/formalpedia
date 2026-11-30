-- Prove2me | Theorems.hex_af.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_val_specializes
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.val_specializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:43.375775+00:00
-- url     : https://prove2.me/theorems/af1035c4-166a-4025-90b8-6e795a8c6b28
-- title:
--   Coord Extend: val specializes
-- statement:
--   The Coord Extend construction uses the val specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L48-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L48-L70

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_fb.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuativeLiftExistsUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.CoordExtend
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.val_specializes {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (τ : CommRingCat.of R ⟶ CommRingCat.of S) (f : Spec (CommRingCat.of R) ⟶ X)
    (w : centre (Spec.map τ ≫ f) ⤳ centre f) (s : X.presheaf.stalk (centre f)) :
    val (Spec.map τ ≫ f) ((X.presheaf.stalkSpecializes w).hom s) = τ.hom (val f s) := by sorry
