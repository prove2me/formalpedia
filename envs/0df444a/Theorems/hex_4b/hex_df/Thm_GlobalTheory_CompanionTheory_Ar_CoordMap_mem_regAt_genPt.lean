-- Prove2me | Theorems.hex_4b.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_mem_regAt_genPt
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.mem_regAt_genPt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:45.561443+00:00
-- url     : https://prove2.me/theorems/4bdfa0b1-f524-43fe-a803-e342231409c7
-- title:
--   Coord Map: mem reg At gen Pt
-- statement:
--   The Coord Map construction uses the mem reg At gen Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L169-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L169-L175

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

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.mem_regAt_genPt (hg : IsCptGen ξ) (h : genPt ξ ⤳ genPt ξ) (a : Ω) :
    a ∈ regAt ξ ⟨genPt ξ, h⟩ := by sorry
