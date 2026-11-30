-- Prove2me | Theorems.hex_b4.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_gm_specializes
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_specializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:42.243423+00:00
-- url     : https://prove2.me/theorems/b479808c-f449-4315-ad1d-c1adbac65d5e
-- title:
--   Coord Extend: gm specializes
-- statement:
--   The Coord Extend construction uses the gm specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L75-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L75-L80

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

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_specializes (ξ : Spec (CommRingCat.of Ω) ⟶ X) {p q : X} (hp : genPt ξ ⤳ p) (hq : genPt ξ ⤳ q)
    (w : p ⤳ q) (t : X.presheaf.stalk q) :
    gm ξ hp ((X.presheaf.stalkSpecializes w).hom t) = gm ξ hq t := by sorry
