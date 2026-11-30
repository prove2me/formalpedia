-- Prove2me | Theorems.hex_b7.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_inChart_open_iff
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.inChart_open_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:23.148188+00:00
-- url     : https://prove2.me/theorems/b7f2f2cd-686e-4368-acfb-ae81a9edb004
-- title:
--   Coord Map: in Chart open iff
-- statement:
--   The Coord Map construction uses the in Chart open iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L145-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L145-L150

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ W}

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.inChart_open_iff {V : Scheme.{0}} (j : V ⟶ W) [IsOpenImmersion j]
    {ζ : Spec (CommRingCat.of Ω) ⟶ V} (h : ζ ≫ j = ξ) {κ : Type} (y : κ → Ω) (c : κ) (w : V)
    (hw : genPt ζ ⤳ w) (hw' : genPt ξ ⤳ j w) :
    InChart ζ y c ⟨w, hw⟩ ↔ InChart ξ y c ⟨j w, hw'⟩ := by sorry
