-- Prove2me | Theorems.hex_5b.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_gm_germ
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_germ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:41.56581+00:00
-- url     : https://prove2.me/theorems/5babe7fa-eaa3-404d-84df-c6d098970688
-- title:
--   Coord Extend: gm germ
-- statement:
--   The Coord Extend construction uses the gm germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L82-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L82-L91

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

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_germ (ξ : Spec (CommRingCat.of Ω) ⟶ X) {U : X.Opens} {p q : X} (hp : genPt ξ ⤳ p)
    (hq : genPt ξ ⤳ q) (hpU : p ∈ U) (hqU : q ∈ U) (g : Γ(X, U)) :
    gm ξ hp ((X.presheaf.germ U p hpU).hom g) = gm ξ hq ((X.presheaf.germ U q hqU).hom g) := by sorry
