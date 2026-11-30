-- Prove2me | Theorems.hex_8a.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_CoordExtend_inChart_of_goodChart
-- name    : GlobalTheory.CompanionTheory.Ar.CoordExtend.inChart_of_goodChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:51.755115+00:00
-- url     : https://prove2.me/theorems/8ab5f0e2-a2df-452c-83c8-9189ff19a414
-- title:
--   Coord Extend: in Chart of good Chart
-- statement:
--   The Coord Extend construction uses the in Chart of good Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L193-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuativeLiftExistsUnique.lean#L193-L230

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

theorem GlobalTheory.CompanionTheory.Ar.CoordExtend.inChart_of_goodChart {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
    (hT : CoordTie ℤ ξ x) {C : Type} [Field C] (V : ValuationSubring C)
    (z : Spec (CommRingCat.of V) ⟶ X) (hz : genPt ξ ⤳ centre z)
    (h : genPt ξ ⤳ centre (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z)) {c : κ}
    (hg : GoodChart V ξ x (Spec.map (CommRingCat.ofHom (algebraMap V C)) ≫ z) h c) :
    InChart ξ x c ⟨centre z, hz⟩ := by sorry
