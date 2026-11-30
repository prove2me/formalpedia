-- Prove2me | Theorems.hex_cc.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_gm_inj
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:12:26.389316+00:00
-- url     : https://prove2.me/theorems/ccffa4c1-c79a-4c73-95fc-70766d9b6815
-- title:
--   Coord Extend: gm inj
-- statement:
--   The Coord Extend construction uses the gm inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L28-L30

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

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.gm_inj {ξ : Spec (CommRingCat.of Ω) ⟶ X} (hG : IsCptGen ξ) {p : X} (h : genPt ξ ⤳ p) :
    Function.Injective (gm ξ h) := by sorry
