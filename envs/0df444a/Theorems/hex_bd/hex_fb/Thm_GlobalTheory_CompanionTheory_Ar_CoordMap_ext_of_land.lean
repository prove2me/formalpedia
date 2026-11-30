-- Prove2me | Theorems.hex_bd.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_ext_of_land
-- name    : GlobalTheory.CompanionTheory.Ar.CoordMap.ext_of_land
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:32:18.063602+00:00
-- url     : https://prove2.me/theorems/bdfb31af-6b0d-4077-9806-9e813d5c0d84
-- title:
--   Coord Map: ext of land
-- statement:
--   The Coord Map construction uses the ext of land property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L230-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/DominatesOfCoordsRegular.lean#L230-L244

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
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
  {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.CoordMap.ext_of_land {P : Scheme.{0}} {ζ : Spec (CommRingCat.of Ω') ⟶ P} (hg : IsCptGen ζ)
    (hall : ∀ q, genPt ζ ⤳ q) (U : X.Opens) (hU : IsAffineOpen U) (a b : P ⟶ X)
    (ha : ∀ w, a w ∈ U) (hb : ∀ w, b w ∈ U) (h : ζ ≫ a = ζ ≫ b) : a = b := by sorry
